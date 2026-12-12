(() => {
'use strict';
const $ = id => document.getElementById(id);
const on = (id,fn) => $(id).addEventListener('click',fn);
const fmt = x => x.toLocaleString('en-US');
const BASE = LAB.base, INITIAL = BASE+'3', KEY = 'schurlab-v1';
const maxWorkers = Math.max(1,Math.min(4,(navigator.hardwareConcurrency||3)-1));
const DEFAULT = {seed:42,seconds:30,threads:Math.min(2,maxWorkers),strategy:'mix'};
const settings = {...DEFAULT};
let memoryOK=true, loadingError='';
const readState=()=>{try{return JSON.parse(localStorage.getItem(KEY)||'{}')||{};}catch{return {};}};
const stored=readState();
const safe539=w=>Schur.valid(w)&&w.length===539;
let candidate = safe539(stored.word)?stored.word:INITIAL;
const previous=candidate;
let bestWord = safe539(stored.best)?stored.best:INITIAL;
let bestScore = Schur.check(bestWord).score;
let history = Array.isArray(stored.history)?stored.history.filter(h=>h&&safe539(h.word)&&typeof h.date==='number'&&Number.isSafeInteger(h.steps)&&Number.isInteger(h.seed)&&Number.isInteger(h.threads)&&Number.isInteger(h.seconds)&&['mix','repair','explore','restart'].includes(h.strategy)).slice(0,10):[];
let reference=BASE, viewing=false;
if(location.hash.startsWith('#w=')){
  const shared=location.hash.slice(3);
  if(safe539(shared)){
    candidate=shared;
  }else if(Schur.valid(shared)){
    reference=shared;viewing=true;
  }else loadingError='Invalid shared coloring. Your saved board is still available.';
  // Replace a consumed link so a reload restores subsequent work.
  try{window.history.replaceState(null,'',location.pathname+location.search);}catch{}
}
const word=()=>viewing?reference:candidate;
let selected=word().length, report=Schur.check(word(),BASE), focusIndex=0;
let undo=candidate===previous?[]:[previous], redo=[], run=null, toastTimer, workerSource, lastRun=null;
const tiles=[];
const counts=[];
const colorName=['','coral','blue','gold','purple','pink','mint'];
const workerName={mix:'Mixed',repair:'Repair',explore:'Explore',restart:'Restart'};
const cut = list => list.slice(-70);

function toast(text) {
  clearTimeout(toastTimer); $('notify').textContent=text;$('notify').hidden=false;
  toastTimer=setTimeout(()=>$('notify').hidden=true,3900);
}
function save() {
  try {localStorage.setItem(KEY,JSON.stringify({word:candidate,best:bestWord,history}));}
  catch { memoryOK=false; }
}
function reconsider(w,score) {
  if(safe539(w)&&score<bestScore){bestWord=w;bestScore=score;}
}
function openModal(title,markup) {
  const d=$('popup');$('dt').textContent=title;$('dc').innerHTML=markup;
  if(!d.open)d.showModal();
  d.scrollTop=0;
}
function closeModal(){ $('popup').close(); }
on('close',closeModal);
$('popup').addEventListener('click',e=>{
  if(e.target!==$('popup'))return;
  const b=e.target.getBoundingClientRect();
  if(e.clientX<b.left||e.clientX>b.right||e.clientY<b.top||e.clientY>b.bottom)closeModal();
});

for(let i=1;i<=539;i++){
  const btn=document.createElement('button');
  btn.type='button';btn.className='cell';btn.textContent=i;btn.tabIndex=-1;
  btn.addEventListener('click',()=>select(i));
  btn.addEventListener('focus',()=>{ if(selected!==i)select(i); });
  tiles[i]=btn;$('grid').append(btn);
}
for(let c=1;c<=6;c++){
  const el=document.createElement('span');el.className='sw c'+c;
  el.innerHTML='<i>'+c+'</i><span></span>';$('counts').append(el);counts[c]=el;
  const pick=document.createElement('div');pick.className='c'+c;
  pick.innerHTML='<button type="button" id="pick'+c+'">'+c+'</button><small></small>';
  $('palette').append(pick);
  on('pick'+c,()=>paint(c));
}
function refreshBoard() {
  const active=report.conflicts[focusIndex]||[];
  const show=$('filter').value, w=word();
  for(let i=1;i<=539;i++){
    const cell=tiles[i];
    cell.hidden=i>report.n;
    if(cell.hidden)continue;
    const color=w[i-1],hits=report.incidence[i],mate=active.includes(i),sel=i===selected;
    const dim=!sel&&((show==='bad'&&!hits)||(show==='diff'&&BASE[i-1]===color));
    const cls='cell c'+color+(hits?' bad':'')+(sel?' sel':'')+(mate&&!sel?' mate':'')+(dim?' dim':'');
    if(cell.className!==cls)cell.className=cls;
    const label='Number '+i+' · color '+color+' ('+colorName[color]+') · '+hits+' conflict'+(hits===1?'':'s');
    if(cell.title!==label){cell.title=label;cell.setAttribute('aria-label',label);}
    const value=show==='codes'?color:String(i);
    if(cell.textContent!==value)cell.textContent=value;
    if(cell.tabIndex!==(sel?0:-1)) cell.tabIndex=sel?0:-1;
    cell.setAttribute('aria-pressed',String(sel));
  }
  for(let c=1;c<=6;c++){
    counts[c].lastChild.textContent=report.counts[c];
    counts[c].setAttribute('aria-label','Color '+c+' has '+report.counts[c]+' entries');
  }
  $('checkedPairs').textContent=fmt(report.pairs)+' sums checked';
}
function refreshInspector(){
  const w=word(),score=report.score;
  const t=report.conflicts[focusIndex];
  const cost=Schur.costs(w,report,selected);
  $('ordinal').textContent=score?(focusIndex+1)+' / '+fmt(score):'';
  $('prev').disabled=$('next').disabled=score<2||!!run;
  $('prev').parentElement.hidden=!score;
  $('inspectTitle').textContent=score?'Conflict inspector':'All sums clear';
  const eq=$('equation');
  eq.replaceChildren();
  if(t){
    t.forEach((v,j)=>{
      if(j){const op=document.createElement('b');op.textContent=j===1?'+':'=';eq.append(op);}
      const b=document.createElement('button');b.type='button';b.textContent=v;
      b.className='c'+w[v-1]+(v===selected?' active':'');
      b.title='Inspect number '+v;
      b.onclick=()=>{select(v,true);reveal(v);};eq.append(b);
    });
    $('why').textContent='All three use color '+w[t[0]-1]+'. '+(t[0]===t[1]?'A number can be used twice.':'Select any term to inspect its alternatives.');
  }else{
    eq.innerHTML='<div class="clean">✓ '+fmt(report.pairs)+' sums checked</div>';
    $('why').textContent=viewing&&reference===BASE?'McKenna’s 538 passes the direct check. The reference is locked so you can compare it with your own board.':'No monochromatic sum found. Export Lean source for independent verification.';
  }
  $('editLabel').textContent=viewing?'Inspect number':run?'Selected number':'Edit number';
  $('jump').max=w.length;$('jump').value=selected;
  for(let c=1;c<=6;c++){
    const p=$('pick'+c),s=p.nextElementSibling;
    p.setAttribute('aria-pressed',String(+w[selected-1]===c));
    p.disabled=viewing||!!run;
    p.setAttribute('aria-label','Color '+c+' · '+fmt(cost[c-1])+' total conflicts');
    s.textContent=fmt(cost[c-1]);s.className=cost[c-1]<score?'good':'';
  }
  let picked=report.incidence[selected];
  $('prediction').textContent=(viewing?'Read only. ':run?'Stop the search to edit. ':'')+'Tile '+selected+' is in '+fmt(picked)+' conflict'+(picked===1?'':'s')+'. Numbers below colors predict total conflicts after a move.';
}
function actionIcon(kind,text){
  $('run').querySelector('use').setAttribute('href','#i-'+kind);
  $('run').querySelector('span').textContent=text;
}
function refreshTools(){
  const ref=word()===BASE,active=!!run;
  study.sync(word(),active);
  $('goal').setAttribute('aria-pressed',String(!viewing));$('ref').setAttribute('aria-pressed',String(viewing));
  $('ref').lastElementChild.textContent=reference===BASE?'Reference':'Imported';
  $('ref').disabled=$('goal').disabled=active;
  $('undo').disabled=active||viewing||!undo.length;
  $('redo').disabled=active||viewing||!redo.length;
  $('reset').disabled=active||(viewing?ref:candidate===INITIAL);
  $('history').disabled=$('import').disabled=$('sample').disabled=active;
  $('score').textContent=fmt(report.score);$('score').classList.toggle('clear',!report.score);
  $('edits').textContent=report.changes.length;$('best').textContent=viewing?538:fmt(bestScore);
  $('bestLabel').textContent=viewing?'Length':'Best seen';
  $('restore').hidden=active||viewing||bestScore>=report.score;
  $('historyN').textContent=history.length?'('+history.length+')':'';
  $('options').disabled=viewing||active;
  $('runTitle').textContent=viewing?(ref?'538 reference':'Imported 538'):active?'Searching 539':'Search for 539';
  $('badge').textContent=active?'Running':!report.score?'Clear':viewing?'Conflicts':lastRun?'Stopped':'Ready';
  $('badge').parentElement.parentElement.classList.toggle('running',active);
  const tally=settings.threads+' worker'+(settings.threads===1?'':'s')+' · '+settings.seconds+'s · '+workerName[settings.strategy];
  $('live').hidden=!active&&!lastRun||viewing;
  $('traces').hidden=!active||viewing;
  if(active){actionIcon('stop','Stop search');$('status').textContent=tally;}
  else if(viewing){actionIcon('play',ref?'Return to 539':'Extend to 539');$('status').textContent=ref?'Published coloring · Read only':'Import a new word or try extending this one.';}
  else if(!report.score){actionIcon('download','Export Lean source');$('status').textContent='Passed in this browser. Check in Lean before reporting.';}
  else{actionIcon('play','Run search');$('status').textContent=tally+' · Local';}
}
function render(){refreshBoard();refreshInspector();refreshTools();}
function select(i,keep=false){
  selected=Math.min(report.n,Math.max(1,i));
  const curr=report.conflicts[focusIndex];
  if(!keep&&!curr?.includes(selected)){
    const other=report.conflicts.findIndex(t=>t.includes(selected));
    if(other>=0)focusIndex=other;
  }
  refreshBoard();refreshInspector();
}
function reveal(i){
  const g=$('grid'),t=tiles[i],r=g.getBoundingClientRect(),p=t.getBoundingClientRect();
  if(p.bottom>r.bottom||p.top<r.top)g.scrollTop+=p.top-r.top-r.height/2;
}
function setWord(w,{push=true,pick=w.length,retain=false}={}){
  if(!Schur.valid(w))throw Error('Invalid coloring');
  if(!retain)lastRun=null;
  if(w.length===538){viewing=true;reference=w;}
  else{
    if(push&&candidate!==w){undo=cut([...undo,candidate]);redo=[];}
    candidate=w;viewing=false;
  }
  report=Schur.check(w,BASE);focusIndex=0;selected=pick;
  if(report.score){
    const found=report.conflicts.findIndex(t=>t.includes(selected));
    if(found>=0)focusIndex=found;
    else if(!report.incidence[selected]&&pick===w.length)selected=report.conflicts[0][2];
  }
  reconsider(w,report.score);
  render();save();reveal(selected);
  if(!report.score&&!viewing)toast('Zero conflicts. Export this candidate and verify it independently.');
}
function paint(c){
  if(run||viewing||+candidate[selected-1]===c)return;
  setWord(Schur.replace(candidate,selected,c),{pick:selected});
}
function step(d){
  if(!report.score||run)return;
  focusIndex=(focusIndex+d+report.score)%report.score;
  const i=report.conflicts[focusIndex][2];select(i,true);reveal(i);
}
on('prev',()=>step(-1));on('next',()=>step(1));
on('ref',()=>{if(!viewing)setWord(reference,{push:false,retain:true});});
on('goal',()=>{if(viewing)setWord(candidate,{push:false,retain:true});});
on('sample',()=>{setWord(LAB.near);toast('Example with two conflicts. Both must be eliminated.');});
on('restore',()=>setWord(bestWord));
on('undo',()=>{if(!run&&!viewing&&undo.length){redo.push(candidate);setWord(undo.pop(),{push:false,pick:selected});}});
on('redo',()=>{if(!run&&!viewing&&redo.length){undo.push(candidate);setWord(redo.pop(),{push:false,pick:selected});}});
on('reset',()=>{if(viewing)setWord(BASE);else setWord(INITIAL);$('filter').value='all';refreshBoard();});
$('filter').onchange=refreshBoard;
$('jumpForm').onsubmit=e=>{e.preventDefault();const i=Number($('jump').value);if(Number.isInteger(i)&&i>=1&&i<=report.n){select(i);reveal(i);}};
$('grid').onkeydown=e=>{
  if(e.ctrlKey||e.metaKey||e.altKey)return;
  const cols=getComputedStyle($('grid')).gridTemplateColumns.trim().split(/\s+/).length;
  const delta={ArrowRight:1,ArrowLeft:-1,ArrowDown:cols,ArrowUp:-cols,Home:1-selected,End:report.n-selected};
  if(Object.hasOwn(delta,e.key)){
    e.preventDefault();select(selected+delta[e.key]);tiles[selected].focus();reveal(selected);
  }else if(/^[1-6]$/.test(e.key)){e.preventDefault();paint(+e.key);}
};

function configure(){
  const opts=(arr,current)=>arr.map(([key,name])=>'<option value="'+key+'" '+(key===current?'selected':'')+'>'+name+'</option>').join('');
  openModal('Search settings',
    '<p>Each worker searches its own coloring on this device. You keep the best result. The search stops when you switch tabs or reach the time limit.</p>'+
    '<form id="config"><label>Search strategy<select id="method">'+opts(Object.entries(workerName),settings.strategy)+'</select></label>'+
    '<p class="small" id="description"></p><label>Parallel workers<select id="threads">'+opts(Array.from({length:maxWorkers},(_,i)=>[i+1,String(i+1)]),settings.threads)+'</select></label>'+
    '<label>Time limit<select id="limit">'+opts([[5,'5 seconds'],[15,'15 seconds'],[30,'30 seconds'],[60,'1 minute'],[120,'2 minutes'],[300,'5 minutes']],settings.seconds)+'</select></label>'+
    '<label>First worker seed<input id="rng" type="number" min="1" max="2147483647" required value="'+settings.seed+'"></label>'+
    '<p class="small">The seed controls the move sequence. The number of moves in a timed run depends on your device.</p>'+
    '<div class="btns"><button type="submit" class="primary">Save settings</button><button type="button" id="fresh">Randomize seed</button></div></form>');
  const explanations={mix:'Start with Restart, then Explore and Repair as workers become available.',restart:'Break out of local minima with larger changes and fresh starts.',explore:'Favor new arrangements further from the reference. This bias never excludes a candidate.',repair:'Prefer local changes that remove conflicts while keeping much of the current board.'};
  $('method').onchange=()=>$('description').textContent=explanations[$('method').value];$('method').onchange();
  on('fresh',()=>{$('rng').value=1+Math.floor(Math.random()*2147483647);});
  $('config').onsubmit=e=>{
    e.preventDefault();Object.assign(settings,{threads:+$('threads').value,seed:+$('rng').value,seconds:+$('limit').value,strategy:$('method').value});
    closeModal();lastRun=null;refreshTools();toast('Settings saved for this tab.');
  };
}
on('options',configure);
function updateProgress(job){
  const elapsed=(performance.now()-job.start)/1000;
  const count=job.work.reduce((a,p)=>a+p.steps,0);
  $('progressText').textContent=fmt(count)+' moves';
  $('time').textContent=elapsed.toFixed(1)+'s / '+job.seconds+'s';
  $('runtime').value=Math.min(1,elapsed/job.seconds);
  for(const p of job.work){
    p.row.firstChild.textContent=workerName[p.mode]+' · '+p.seed;
    p.row.lastChild.textContent=fmt(p.steps)+' moves · best '+p.score;
  }
  return count;
}
function stopSearch(reason,silent=false){
  if(!run)return;
  const j=run;run=null;
  clearInterval(j.timer);clearTimeout(j.end);
  for(const p of j.work)p.worker.terminate();
  const steps=updateProgress(j);
  if(candidate!==j.initial){undo=cut([...undo,j.initial]);redo=[];}
  lastRun={steps,initialScore:j.startScore};
  if(steps>0){
    history.unshift({word:candidate,initial:j.initial,date:Date.now(),seed:j.seed,threads:j.threads,seconds:j.seconds,strategy:j.strategy,steps,initialScore:j.startScore,
      progress:j.work.map(p=>({seed:p.seed,mode:p.mode,steps:p.steps,best:p.score}))});
    history=history.slice(0,10);
  }
  render();save();
  if(!silent)toast(reason);
}
function startSearch(){
  if(!window.Worker){toast('This browser cannot start a worker. You can still check and edit colorings.');return;}
  if(run||viewing||!report.score)return;
  const j={...settings,initial:candidate,startScore:report.score,start:performance.now(),work:[]};
  run=j;lastRun=null;$('traces').replaceChildren();
  try{
    workerSource ||= URL.createObjectURL(new Blob([LAB.worker],{type:'text/javascript'}));
    for(let i=0;i<j.threads;i++){
      const mode=j.strategy==='mix'?['restart','explore','repair','restart'][i]:j.strategy;
      const seed=(j.seed-1+i*10007)%2147483647+1;
      const worker=new Worker(workerSource);
      const row=document.createElement('div');row.innerHTML='<span></span><span></span>';$('traces').append(row);
      const p={worker,row,seed,mode,steps:0,score:j.startScore};j.work.push(p);
      worker.onerror=e=>{if(run===j){e.preventDefault();stopSearch('Worker failed. The last checked coloring was kept.');}};
      worker.onmessage=e=>{
        if(run!==j)return;
        const d=e.data;
        if(d.type!=='progress'||!safe539(d.word)||!Number.isInteger(d.score)||!Number.isSafeInteger(d.steps)){
          stopSearch('Search error. The last checked coloring was kept.');return;
        }
        p.steps=d.steps;p.score=d.score;
        if(d.score>=report.score)return;
        const checked=Schur.check(d.word,BASE);
        if(checked.score!==d.score){
          stopSearch('Worker and direct check disagree. Candidate rejected.');return;
        }
        report=checked;candidate=d.word;focusIndex=0;
        selected=report.conflicts[0]?.[2]||539;
        reconsider(candidate,report.score);render();save();
        if(!report.score){stopSearch('Zero conflicts. Check the candidate independently in Lean.');doExport();}
      };
      worker.postMessage({type:'start',word:j.initial,baseline:BASE,mode,seed});
    }
    updateProgress(j);refreshTools();refreshInspector();
    j.timer=setInterval(()=>{if(run===j)updateProgress(j);},250);
    j.end=setTimeout(()=>{if(run===j)stopSearch('Time limit reached. Best board kept.');},j.seconds*1000);
  }catch{stopSearch('Could not start the local search. Check your browser settings.');}
}
on('run',()=>{
  if(run){stopSearch('Search stopped. Best board kept.');return;}
  if(viewing){setWord(reference===BASE?candidate:Schur.extend(reference));return;}
  if(!report.score){doExport();return;}
  startSearch();
});
document.addEventListener('visibilitychange',()=>{
  if(document.hidden&&run)stopSearch('Search stopped because this tab was hidden.');
});
window.addEventListener('pagehide',()=>{if(run)stopSearch('',true);});
on('history',()=>{
  openModal('Search history','<p>Your last ten runs and best coloring are kept in this browser. Load a board to continue from it.</p>'+
    '<p class="small">Download a run as JSON to <a href="https://github.com/placeparks/lean-proofs/tree/main/SchurLab#replay-a-search">replay it with Node.js</a>. It includes both the starting and final boards, seeds and reported move counts.</p>'+
    '<div id="records"></div><div class="btns"><button id="clearRuns">Clear history</button></div>');
  const rows=$('records');
  for(const r of [{word:bestWord},...history]){
    const el=document.createElement('div');el.className='record row';
    const name=document.createElement('div');name.textContent=(r.date?new Date(r.date).toLocaleString():'Best seen')+' · '+fmt(Schur.check(r.word).score)+' conflicts';
    if(r.date){const desc=document.createElement('span');desc.textContent=workerName[r.strategy]+' · seed '+r.seed+' · '+r.threads+' worker'+(r.threads===1?'':'s')+' · '+fmt(r.steps)+' moves';name.append(desc);}
    const load=document.createElement('button');load.textContent='Load';load.disabled=!!run;
    load.onclick=()=>{closeModal();setWord(r.word);};
    el.append(name);
    if(safe539(r.initial)&&Array.isArray(r.progress)){
      const log=document.createElement('button');log.textContent='Run JSON';
      log.onclick=()=>download('SchurRun-'+r.date+'.json',JSON.stringify({
        version:1,tool:'SchurLab',initial:r.initial,word:r.word,
        progress:r.progress.map(({mode,seed,steps,best})=>({mode,seed,steps,best})),
        comparison:'Adam McKenna · https://doi.org/10.5281/zenodo.23937655 · https://creativecommons.org/licenses/by/4.0/',
        modified:true
      },null,2)+'\n','application/json');
      el.append(log);
    }
    el.append(load);rows.append(el);
  }
  $('clearRuns').disabled=!!run;
  on('clearRuns',()=>{
    if($('clearRuns').textContent==='Clear history'){$('clearRuns').textContent='Confirm clear history and best';return;}
    history=[];bestWord=candidate;bestScore=Schur.check(candidate).score;save();closeModal();refreshTools();toast('History cleared. Your working board is unchanged.');
  });
});
function download(name,text,type='text/plain'){
  const blob=new Blob([text],{type:type+';charset=utf-8'}),url=URL.createObjectURL(blob);
  const a=document.createElement('a');a.href=url;a.download=name;document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),30000);
}
function doExport(source=word()){
  const r=Schur.check(source,BASE), n=r.n;
  const title=r.score?'Export coloring':'Check in Lean';
  const message=r.score?'This board has '+fmt(r.score)+' conflict'+(r.score===1?'':'s')+'. Fix all conflicts to enable a Lean witness.':'All '+fmt(r.pairs)+' sums passed the JavaScript check. Download the standalone file and run <code>lean -DwarningAsError=true Schur'+n+'.lean</code> with Lean 4.19.0. No Mathlib is needed.';
  openModal(title,'<p>'+message+'</p><label for="outputWord">'+n+' digits · one per integer</label><textarea id="outputWord" spellcheck="false" readonly></textarea>'+
    '<div class="btns"><button id="dlLean" class="primary" '+(r.score?'disabled':'')+'>Lean source</button><button id="dlRaw">Text</button><button id="dlData">JSON</button><button id="copyWord">Copy digits</button></div>'+
    '<p class="small" style="margin-top:16px">The browser does not run Lean. The exported proof uses <code>native_decide</code>, which trusts the compiler and runtime. JSON includes the coloring, conflict count and edits to the reference.</p><p class="small">Reference data by <a href="https://doi.org/10.5281/zenodo.23937655">Adam McKenna</a>, <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>. Retain attribution for derivative colorings.</p>');
  $('outputWord').value=source;
  on('dlRaw',()=>download('Schur'+n+'.txt',source+'\n'));
  on('dlData',()=>download('Schur'+n+'.json',JSON.stringify({
    version:1,length:n,word:source,score:r.score,sumsChecked:r.pairs,changes:r.changes,
    comparison:'Adam McKenna · https://doi.org/10.5281/zenodo.23937655 · https://creativecommons.org/licenses/by/4.0/',
    modified:source!==BASE,tool:'SchurLab · https://hannanshoukat.com/schur'
  },null,2)+'\n','application/json'));
  on('dlLean',()=>{if(!r.score)download('Schur'+n+'.lean',Schur.lean(source,LAB.lean));});
  on('copyWord',async()=>{
    try{await navigator.clipboard.writeText(source);$('copyWord').textContent='Copied';}
    catch{$('outputWord').select();$('copyWord').textContent='Use Ctrl/Cmd+C';}
  });
}
on('export',()=>doExport());on('verify',()=>doExport(BASE));
on('share',async()=>{
  const link='https://hannanshoukat.com/schur#w='+word();
  try{await navigator.clipboard.writeText(link);toast('Link copied. It contains the current coloring.');}
  catch{openModal('Share this board','<p>Copy this link. The coloring stays in the URL fragment.</p><textarea readonly id="urlField"></textarea>');$('urlField').value=link;$('urlField').select();}
});
on('import',()=>{
  openModal('Import a coloring','<p>Paste digits 1–6 or a SchurLab JSON export. A 539-digit word replaces the search board with undo available. A 538-digit word opens in the read-only comparison tab.</p>'+
    '<label>Coloring<textarea id="newWord" placeholder="Paste your 538 or 539 digits…" spellcheck="false" maxlength="65537"></textarea></label><label>Or choose a local file<input type="file" id="fromFile" accept=".txt,.word,.json,text/plain,application/json"></label>'+
    '<p role="status" id="inputInfo" class="small"></p><div class="btns"><button id="openWord" class="primary" disabled>Load coloring</button><button id="original">Use McKenna’s 538</button></div>');
  let parsed;
  const reportImport=()=>{
    const msg=$('inputInfo');
    try{
      parsed=Schur.parse($('newWord').value);const r=Schur.check(parsed);
      msg.textContent=parsed.length+' digits · '+fmt(r.score)+' conflicts · '+fmt(r.pairs)+' sums checked';
      msg.className='small';$('openWord').disabled=false;
    }catch(e){parsed=null;msg.textContent=e.message;msg.className='small error';$('openWord').disabled=true;}
  };
  $('newWord').oninput=reportImport;
  $('fromFile').onchange=async e=>{
    const file=e.target.files[0];if(!file)return;
    const output=$('newWord');
    try{
      if(file.size>65536)throw Error('Please choose a file under 64 KB.');
      const text=await file.text();if(!output.isConnected)return;
      output.value=text;reportImport();
    }catch(err){$('openWord').disabled=true;$('inputInfo').textContent=err.message;}
  };
  on('openWord',()=>{if(parsed){setWord(parsed);closeModal();}});
  on('original',()=>{setWord(BASE);closeModal();});
});

on('bound',()=>{
  openModal('From 39 to 51 edits',
    '<p><strong>Start with McKenna’s 538.</strong> If 539 gets color 3, then 68 and 471 cannot both stay color 3. They add to 539. There are 28 disjoint pairs like this, so at least 28 old entries must change.</p>'+
    '<p>Suppose one endpoint switches to color <em>k</em>. Look for sums that this switch would break. Whenever their other entries all have color <em>k</em>, at least one of those entries must change too. Count only groups with no shared positions. These extra edits are separate from the 28 since their old color is different.</p>'+
    '<p>Trying both endpoints and all five replacement colors guarantees 11 extra edits in this case. Repeat with one pair for each possible color of 539.</p>'+
    '<table><thead><tr><th>Color</th><th>Pair</th><th>Forced</th><th>Extra</th><th>Total</th></tr></thead><tbody>'+
    [[1,'49+490',60,15],[2,'18+521',42,11],[3,'68+471',28,11],[4,'20+519',33,8],[5,'33+506',31,8],[6,'145+394',61,15]].map(([c,p,a,b])=>'<tr><td>'+c+'</td><td>'+p+'</td><td>'+a+'</td><td>'+b+'</td><td><strong>'+(a+b)+'</strong></td></tr>').join('')+
    '</tbody></table><p>The smallest total gives <strong>39</strong>. Repeating the argument with up to eight pairs and checking that every branch has enough disjoint groups raises the bound to <strong>51</strong>. Both bounds concern this exact reference. Neither decides whether a 539-coloring exists.</p>'+
    '<div class="btns"><button class="primary" id="dlStrong">51 edits · Stronger.lean</button><button id="dlDist">39 edits · Distance.lean</button></div>'+
    '<p class="small" style="margin-top:16px">Check either file with Lean 4.19.0, for example <code>lean -DwarningAsError=true Stronger.lean</code>. The finite checks use <code>native_decide</code> and trust the compiler and runtime.</p>');
  on('dlStrong',()=>download('Stronger.lean',LAB.stronger));
  on('dlDist',()=>download('Distance.lean',LAB.distance));
});
on('guide',()=>{
  openModal('How it works',
    '<h3>1. Find a conflict</h3><p>Each tile is a number. If 1 and 2 have the same color, even 1 + 1 = 2 breaks the rule. A dot marks every tile in a conflict. Use the inspector arrows to step through the sums.</p>'+
    '<h3>2. Try a move</h3><p>Pick a tile or a number in the equation. Under each color you’ll see how many conflicts the whole board would have after that move. Select a color to apply it. On the grid, arrow keys move and 1–6 recolor. Use “Color IDs” for a numeric view.</p>'+
    '<h3>3. Run a search</h3><p>Local workers try changes in parallel and can accept temporary setbacks. The board displays only improvements after a separate full check. Search stops at the time limit, when you switch tabs or when you press Stop. Use settings to change the seed and strategy.</p>'+
    '<h3>4. Test the near miss</h3><p>Choose Boards for the original example and 59 more. The two-conflict barrier section lets you test a change and see the other sums it breaks. Lean proves a solution needs at least 45 edits from the original board. The other 59 have their own constraints.</p>'+
    '<p class="small">The comparison tab is read-only. Export a clear board to check it with Lean. This browser saves your working board, best result and ten recent searches locally. A share link includes the coloring. No search data is submitted automatically.</p>');
});
const study = setupResearch({$,on,openModal,closeModal,download,toast,
  load(w,pick){
    if(run)return;
    $('filter').value='all';
    setWord(w,{pick});
    $('lab').scrollIntoView({block:'start'});
    $('goal').focus({preventScroll:true});
  }
});
if(report.score&&!report.incidence[selected])selected=report.conflicts[0][2];
reconsider(word(),report.score);render();save();
if(loadingError)toast(loadingError);
else if(!memoryOK)toast('Saving is unavailable. Export your work before leaving.');
})();
