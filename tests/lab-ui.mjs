// Run with an installed playwright-core package and a running Incentive Lab.
import {chromium} from 'playwright-core';
const origin=new URL(process.argv[2]||"http://127.0.0.1:8796").origin;
const boot=async()=>chromium.launch({executablePath:process.env.CHROMIUM || undefined});
const errs=[];
const open=async (b,w=1410,h=990,hash='')=>{
 const p=await b.newPage({viewport:{width:w,height:h}});
 p.on('console',m=>{if(m.type()==='error') {errs.push(m.text());console.log('ERROR',m.text())}});
 p.on('pageerror',err=>{errs.push(err.message);console.log('ERROR',err)});
 p.on('response',x=>{if (x.status()>=400) errs.push(x.status()+" "+x.url())});
 await p.goto(origin+'/'+hash,{waitUntil:'networkidle'});
 await p.evaluate(()=>document.fonts.ready);
 return p;
};
import assert from 'node:assert/strict';
const b=await boot();
const p=await open(b,1410,962);
p.setDefaultTimeout(16000);
const txt=sel=>p.locator(sel).innerText();
const click=sel=>p.locator(sel).first().click();
const assertText=async(sel,s)=>assert((await txt(sel)).includes(s),(await txt(sel))+' missing '+s);
const changed=async(cb)=>{
  const reply=p.waitForResponse(r=>r.url().endsWith('/api/grade'));
  await cb();
  const response=await reply;
  assert.equal(response.status(),200, await response.text().then(x=>x.slice(0,200)));
  await p.waitForSelector('#right:not(.loading) .headline');
  return response.json();
}
const go=async v=>changed(()=>p.selectOption('#examples',v));
const host=async hash=>changed(()=>p.evaluate(h=>location.hash=h,hash));
const field=(s,v)=>p.locator(s).fill(v)
const report=()=>txt('#report');
async function natural(text) {
  await field('#prose',text);
  return changed(()=>click('#check'));
}
try{
await assertText('.headline','Reporting 4 gains 3');
let r=await changed(()=>click('[data-change=second]'));
assert(!r.full.lie);
assert.equal(r.spec.payment,'second');
await assertText('.headline','ties for best');
r=await changed(()=>click('[data-change=back]'));
assert.equal(r.full.lie.gain,'3');
r=await changed(()=>click('[data-info=signal]'));
assert(r.cases.length>1);
r=await changed(()=>click('[data-info=hidden]'));
assert.equal(r.spec.info,'hidden');
console.log('work, runner-up, restore, 3-type clues and averaging passed');
r=await go('auction');
assert.equal(r.full.lie.gain,'1/4');
await assertText('#report','pay');
r=await changed(()=>click('[data-info=hidden]'));
assert.equal(r.scope.lie,null);
await assertText('#report','1/4');
r=await changed(()=>click('[data-info=signal]'));
assert.equal(r.cases[r.scope.lie].gain,'1/8');
assert.equal(r.scope.adaptive,'1/16');
await field('#accuracy','50%'); r=await changed(()=>click('#setAcc')); assert.equal(r.scope.lie,null);
r=await changed(()=>click('[data-open-seen]'));assert.equal(r.full.lie.gain,'1/4');
r=await changed(()=>click('[data-change=repair]')); assert.equal(r.full.lie,null);assert(r.repaired);
console.log('book 13 observable, hidden, noisy signal and repricing passed');
r=await go('wrong'); assert(r.raw.cycle); await assertText('#report','cycle');
const bound=r.raw.limit;
r=await changed(()=>click('[data-change=repair]')); assert.equal(r.full.lie.gain,bound);
r=await changed(()=>click('[data-change=lowest]'));assert(!r.raw.cycle);
r=await go('forecast');assert.equal(r.full.lie.gain,'1/25');
r=await changed(()=>click('[data-change=brier]')); assert(!r.full.lie && !r.full.improvement);
r=await go('leader');assert(!r.full.lie && !!r.full.improvement);
console.log('negative cycle, sharp repair bound, Brier and incumbency passed');
r=await go('challenge');assert(r.full.improvement && !r.full.lie);
r=await changed(()=>click('[data-from="2"][data-to="0"]'));assert(!r.full.improvement);
r=await changed(()=>p.selectOption('#holder','1')); assert(r.full.improvement);
r=await changed(()=>click('[data-change=open-seat]'));assert(!r.full.improvement);
r=await changed(()=>click('[data-change=back]'));assert(r.full.improvement);
console.log('leadership links and holder changes passed');
r=await go('capital'); assert(r.scope.lie!=null);
await click('#edit'); await field('[name=outside]','2');
r=await changed(()=>click('#fields button[type=submit]'));
assert.equal(r.spec.outside,'2');assert(r.scope.exit!=null);await click('[data-focus=exit]');await assertText('.headline','Leaving gains');
r=await natural('Three contractors have private costs of 2, 4 or 7. The lowest quote gets the job and is paid the second-lowest quote. Ties go to the first worker. Each worker sees the other quotes.');
assert(!r.full.lie&&!r.full.exit&&!r.full.improvement);assert.equal(r.rows.length,27);
console.log('capital, entry, outside, participation, new description passed');
await field('#prose','Whoever says they are most likely to succeed gets all the capital, and the loser can challenge them next round.');
await click('#check');
await p.waitForSelector('#reading .notice');
await assertText('#report','change the answer');
assert.equal(await p.locator('#play').count(),0);
console.log('missing meaning asks instead of reporting a verdict');
r=await go('work');
await p.context().grantPermissions(['clipboard-write','clipboard-read'],{origin});
await click('#copy');
await p.waitForSelector('#toast');
const copy=await p.evaluate(()=>navigator.clipboard.readText());
assert(copy.startsWith(origin+'/#run='));
await p.goto(copy);
await p.waitForSelector('#report .headline');
const checkDL=p.waitForEvent('download');await click('#export');
const down=await checkDL;const stream=await down.createReadStream();
let text=''; for await(const b of stream) text+=b.toString();
const result=JSON.parse(text);assert.equal(result.result.id,r.id);
console.log('share + replay + export passed', r.id.slice(0,10));
await click('#studyTab');await p.waitForSelector('.study-records');assert.equal(await p.locator('#study .transcript').count(),192);
for(const view of ["rules","menu"]) {await click("[data-mode="+view+"]");assert.equal(await p.locator("#study .transcript").count(),192)}
await click('.study-records summary');await click('.study-records .transcript summary');
await assertText('.study-records .transcript[open]', 'Returned');
r=await changed(()=>click('.study-card a'));assert.equal(r.spec.payment,'own');

if(process.argv.includes('--models')){
  p.setDefaultTimeout(300000)
  if(await p.locator('#chooseModel [value="*"]').count())await p.selectOption('#chooseModel','*')
  await click('#play')
  await p.waitForSelector('#trials .transcript')
  await p.waitForFunction(()=>document.querySelector('#play').textContent.includes('Run again'))
  assert.equal(await p.locator('#trials .transcript').count(),2)
  await field('#prose','Two workers have private costs of 1, 4 or 5 points. The lowest quote gets the job and is paid their own quote. Ties are shared equally. Each worker sees the rival quote.')
  const read=p.waitForResponse(r=>r.url().endsWith('/api/read'))
  r=await changed(()=>click('#readAI'))
  assert((await (await read).json()).spec)
  assert.equal(r.full.lie.gain,'3')
  console.log('Both live model replies and AI reading passed')
  p.setDefaultTimeout(30000)
}
r=await go('auction')
await click('#estimates summary')
for(const [error,letter] of [['0.05','Still fails'],['1/8','Uncertain']]){
  await field('#errorSize',error)
  await click('#boundForm button')
  await p.waitForSelector('#range .bounds')
  await assertText('#range .bounds>div:first-child',letter)
}
console.log('Error margins passed')
const sections=[['work','#report .headline'],['study','.study-records']]
for(const width of [320,390,768,1280]){
  await p.setViewportSize({width,height:885})
  for (const [view,marker] of sections){
    await p.evaluate(h=>location.hash=h,view)
    await p.waitForSelector(marker)
    const actual=await p.evaluate(()=>document.documentElement.scrollWidth)
    assert.equal(actual,width,view+' width '+width+' produced '+actual)
  }
}
console.log('Mobile and desktop checks passed')
assert.deepEqual(errs,[])
} finally { await b.close() }
