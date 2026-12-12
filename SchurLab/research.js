// The gallery is read-only until the user explicitly loads an example.
function setupResearch(api) {
  'use strict';
  const {$,on,openModal,closeModal,download,toast,load}=api;
  const original=LAB.near;
  const report=Schur.check(original);
  const boards=[{word:original,conflicts:report.conflicts,seed:42},...LAB.candidates];
  const number=i=>String(i).padStart(2,'0');
  const name=i=>i===0?'Original near miss':'Alternative '+number(i);
  let current=-1, running=false;
  const entry=(i)=>{
    if(running)return;
    const board=boards[i], checked=Schur.check(board.word);
    if(checked.n!==539 || checked.score!==2){
      toast('This example did not pass the two-conflict check.');
      return;
    }
    closeModal();
    load(board.word,checked.conflicts[0][2]);
    toast(name(i)+' loaded. Both conflicts count.');
  };
  function sync(w,active){
    current=boards.findIndex(b=>b.word===w);
    running=active;
    const label=$('boardLabel');
    label.hidden=current<0;
    label.textContent=current<0?'':name(current)+' · Seed '+boards[current].seed+' · 2 conflicts';
    for(const id of ['originalBoard','applyDemo','gallery','moreBoards'])$(id).disabled=active;
  }
  function showGallery(alternatives){
    openModal('Two-conflict boards',
      '<p class="small">Compare the original with 59 alternatives. Each fails exactly two of 72,630 sums. Only the original has the published edit bounds.</p>'+
      '<div class="galleryTools"><select id="boardType" aria-label="Filter boards"><option value="all">All boards</option><option value="alt">Alternatives</option><option value="distinct">No equal addends</option><option value="double">Has equal addends</option></select>'+
      '<input type="search" inputmode="numeric" id="findBoard" placeholder="Tile or seed" aria-label="Find a tile in a conflict or a seed"></div>'+
      '<div class="galleryInfo"><span id="found" role="status"></span><span>Choose a board to load it</span></div><div id="choices"></div>');
    const type=$('boardType'), find=$('findBoard'), list=$('choices');
    if(alternatives)type.value='alt';
    const draw=()=>{
      list.replaceChildren();
      boards.forEach(({word,conflicts,seed},i)=>{
        const double=conflicts.some(([x,y])=>x===y);
        if((type.value==='alt'&&i===0)||(type.value==='distinct'&&double)||(type.value==='double'&&!double))return;
        const q=find.value.trim();
        if(q && String(seed)!==q && !conflicts.flat().some(x=>String(x)===q))return;
        const btn=document.createElement('button');
        btn.type='button';btn.className='choice';
        btn.setAttribute('aria-current',String(i===current));
        const title=document.createElement('span');title.className='choiceTitle';title.textContent=name(i);
        const detail=document.createElement('small');detail.textContent='Seed '+seed+(current===i?' · Loaded':'');
        title.append(detail);
        const sums=document.createElement('span');
        for(const [x,y,z] of conflicts){
          const eq=document.createElement('span');
          eq.className='galleryEq c'+word[x-1];
          eq.textContent=x+' + '+y+' = '+z;
          sums.append(eq);
        }
        const arrow=document.createElement('span');arrow.setAttribute('aria-hidden','true');arrow.textContent='→';
        btn.append(title,sums,arrow);
        btn.onclick=()=>entry(i);list.append(btn);
      });
      const n=list.childElementCount;
      $('found').textContent=n+' board'+(n===1?'':'s');
      if(!n)list.textContent='No matches. Try a tile such as 145 or clear the filter.';
      list.scrollTop=0;
    };
    type.onchange=draw;find.oninput=draw;draw();
  }
  on('gallery',()=>showGallery(false));
  on('moreBoards',()=>showGallery(true));
  on('originalBoard',()=>entry(0));
  on('nearProof',()=>{
    openModal('Check the original board',
      '<p>Both files contain the same original 539 digits. Each runs independently with Lean 4.19.0 and its standard library.</p>'+
      '<h3>1. Exactly two conflicts</h3><p>Every ordered choice with x ≤ y is checked, including x = y. The only failing pairs are (145, 145) and (145, 290).</p>'+
      '<button id="exactFile">Exact.lean ↓</button>'+
      '<h3 style="margin-top:22px">2. Edits forced by a repair</h3>'+
      '<p>Near.lean tries the possible repairs in a branching argument. Every branch needs at least 45 edits for zero conflicts, or 34 for at most one. These claims apply only to this starting board.</p>'+
      '<button id="nearFile">Near.lean ↓</button>'+
      '<p class="small" style="margin-top:20px"><code>lean -j2 -DwarningAsError=true Exact.lean</code><br><code>lean -j2 -DwarningAsError=true Near.lean</code></p>'+
      '<p class="small">The files print their axiom dependencies. The finite evaluations use <code>native_decide</code>, which trusts the Lean compiler and runtime. The higher SAT estimates are separate.</p>');
    on('exactFile',()=>download('Exact.lean',LAB.exact));
    on('nearFile',()=>download('Near.lean',LAB.nearProof));
  });
  let chosen=5,groups=[],tile=145,total=0;
  const palette=$('newColors');
  function preview(){
    tile=Number($('pivot').value);
    for(const button of palette.children)button.setAttribute('aria-pressed',String(Number(button.value)===chosen));
    const unchanged=report.score-report.incidence[tile];
    total=Schur.costs(original,report,tile)[chosen-1];
    groups=Blockers.pack(original,tile,chosen);
    const next=total-unchanged;
    $('effect').innerHTML='<div class="effectNumbers"><div><strong>'+next+'</strong> new conflicts</div><div><strong>'+groups.length+'</strong> separate groups</div></div>'+
      '<p>Moving '+tile+' to color '+chosen+(unchanged?' leaves one old conflict.':' clears both old conflicts.')+
      ' If '+tile+' keeps its new color, fixing all '+total+' conflicts requires <strong>at least '+groups.length+' more edits</strong>. Each group needs a different tile to change.</p>';
    $('applyDemo').textContent='Try on board';
  }
  for(let c=1;c<=5;c++){
    const btn=document.createElement('button');
    btn.className='c'+c;btn.type='button';btn.value=c;btn.textContent=c;
    btn.setAttribute('aria-label','Preview color '+c);
    btn.onclick=()=>{chosen=c;preview();};palette.append(btn);
  }
  $('pivot').onchange=preview;
  on('seeGroups',()=>{
    // All triples intersect at tile and are disjoint away from that tile.
    const rows=groups.map(([x,y,z])=>{
      const others=[...new Set([x,y,z].filter(v=>v!==tile))];
      return '<tr><td>'+x+' + '+y+' = '+z+'</td><td>'+others.join(' or ')+'</td></tr>';
    }).join('');
    openModal(groups.length+' separate groups',
      '<p>Keep '+tile+' in color '+chosen+'. For each row, change at least one tile in the right column to break the sum. No tile appears in two rows of that column.</p>'+
      '<p class="small">This counts a disjoint selection from the '+total+' conflicts after the move. A repeated tile counts once. The stronger Lean bounds follow several moves and check all branches.</p>'+
      '<table><thead><tr><th>One-color sum</th><th>Change</th></tr></thead><tbody>'+rows+'</tbody></table>');
  });
  on('applyDemo',()=>{
    if(running)return;
    const next=Schur.replace(original,tile,chosen);
    if(Schur.check(next).score!==total)throw Error('Move preview did not match the direct check.');
    load(original,tile);
    load(next,tile);
    toast('Preview applied. Undo once to see the original near miss.');
  });
  preview();
  return {sync};
}
