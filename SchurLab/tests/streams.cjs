// Replay the fifteen length-700,000 standard SchurLab searches offline.
'use strict';
const fs=require('node:fs'), path=require('node:path'),root=path.join(__dirname,'..')
const {Search}=require(root+'/engine.js'), check=require(root+'/check.js')
const base=fs.readFileSync(root+'/mckenna538.word','utf8').trim()
const word=fs.readFileSync(root+'/near539.word','utf8').trim()
let best=check.check(word).score
const log=[]
for(let j=0;j<15;j++){
  const mode=['repair','explore','restart'][j%3],seed=84601+131*j
  const stream=new Search({mode,seed,baseline:base,word})
  let restartBest=1e6
  for(let i=0;i<700000&&stream.score;i++){
    stream.advance()
    if(stream.score<best){
      const match=stream.progress(0)
      if(check.check(match.word).score!==match.score)throw Error()
      best=match.score
      console.log('improvement',best,match.steps,mode,seed)
      fs.writeFileSync(path.join(process.cwd(),'schurlab-hit-'+best+'-'+seed+'.json'),JSON.stringify({version:1,tool:'SchurLab',word:match.word,initial:word,progress:[{seed,mode,steps:match.steps,best}]}),{flag:'wx'})
    }
    if(stream.restarts)restartBest=Math.min(restartBest,stream.current)
  }
  log.push({seed,mode,steps:stream.steps,best:stream.score,restarts:stream.restarts,restartBest})
  console.log(JSON.stringify(log.at(-1)))

  if(best===0) break
}
