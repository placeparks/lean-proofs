// Full recheck, deliberately independent of the worker's incremental counts.
// This module also runs under Node for regression checks and Lean exports.
const Schur = (() => {
  'use strict';
  function valid(word) {
    return typeof word === 'string' && (word.length===538 || word.length===539) && !/[^1-6]/.test(word);
  }
  function parse(text) {
    if(typeof text !== 'string'||text.length>65536) throw Error('Use a text or JSON file smaller than 64 KB.');
    let word=text.trim();
    if (word.startsWith('{')) {
      try { word=JSON.parse(word).word; } catch { throw Error('Invalid JSON. Expected a word field.'); }
    }
    if(typeof word!=='string') throw Error('The word field should be a string of digits.');
    word=word.replace(/\s/g,'');
    if (!valid(word)) throw Error('Use 538 or 539 digits from 1 to 6. Whitespace is fine. Found '+word.length+' characters.');
    return word;
  }
  function tooSmall(word) { if(!valid(word))throw Error('Invalid Schur coloring.'); }
  function check(word, base) {
    tooSmall(word);
    const s=' '+word, n=word.length, counts=Array(7).fill(0), changes=[], conflicts=[], incidence=new Uint32Array(n+1);
    let pairs=0;
    for(let i=1;i<=n;i++){
      counts[+s[i]]++;
      if(base && i<=538 && s[i]!==base[i-1])changes.push(i);
    }
    // Each pair is encountered once, including a repeated summand.
    for(let x=1;x<=n/2;x++)for(let y=x;y<=n-x;y++){
      pairs++;
      if(s[x]===s[y] && s[y]===s[x+y]){
        conflicts.push([x,y,x+y]); incidence[x]++; if(y!==x)incidence[y]++; incidence[x+y]++;
      }
    }
    return {n,pairs,score:conflicts.length,conflicts,incidence,counts,changes};
  }
  function replace(word,i,c) {
    if(!Number.isInteger(i)||i<1||i>word.length||!Number.isInteger(c)||c<1||c>6)throw Error('Bad position or color.');
    return word.slice(0,i-1)+String(c)+word.slice(i);
  }
  // All triples incident to i, split according to i's role as sum or addend.
  function costs(word,report,i) {
    if(!Number.isInteger(i)||i<1||i>word.length)throw Error('Invalid selection.');
    const s=' '+word,cost=Array(6).fill(report.score-report.incidence[i]);
    for(let x=1;x<=i/2;x++)if(s[x]===s[i-x])cost[+s[x]-1]++;
    for(let y=1;y<=word.length-i;y++)if(y===i||s[y]===s[y+i])cost[+s[y+i]-1]++;
    return cost;
  }
  function lean(word,template){
    if(check(word).score) throw Error('Fix all conflicts before exporting a proof.');
    if(!template.includes('def supplied : String := "123412"')||!template.includes('def target : Nat := 6'))throw Error('Lean template incomplete.');
    const source='/- SchurLab · https://hannanshoukat.com/schur\nReference: Adam McKenna, https://doi.org/10.5281/zenodo.23937655\nCC BY 4.0 https://creativecommons.org/licenses/by/4.0/\nThe exported digits may be edited or supplied by the user. -/\n';
    return source+template.replace('def supplied : String := "123412"','def supplied : String := "'+word+'"')
      .replace('def target : Nat := 6','def target : Nat := '+word.length);
  }
  function extend(word) {
    if(!valid(word)||word.length!==538) throw Error('Expected 538 digits.');
    const scores=[1,2,3,4,5,6].map(c=>check(word+c).score);
    return word+(scores.indexOf(Math.min(...scores))+1);
  }
  return {valid,parse,check,replace,costs,lean,extend};
})();
if(typeof module!=='undefined' && module.exports)module.exports=Schur;
