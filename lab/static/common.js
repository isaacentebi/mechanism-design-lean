export const $ = id => document.getElementById(id)
export const esc = text => String(text ?? '').replace(/[&<>"']/g, ch => ({
  '&':'&amp;', '<':'&lt;', '>':'&gt;', '"':'&quot;', "'":'&#39;'
})[ch])
const paths = {
  link:'M10 13a5 5 0 0 0 7.5.5l3-3a5 5 0 0 0-7-7L12 5m2 6a5 5 0 0 0-7.5-.5l-3 3a5 5 0 0 0 7 7L12 19',
  download:'M4 16v4h16v-4M12 3v12m-5-5 5 5 5-5',
  arrow:'M4 12h16m-6-6 6 6-6 6',
  grid:'M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z',
  sparkle:'M10 4q0 9 9 9-9 0-9 9 0-9-9-9 9 0 9-9ZM19 2v6m-3-3h6',
  edit:'M4 15 16 3l5 5L9 20l-6 1zM13 6l5 5',
  tick:'m4 12 5 5L20 6',
  alert:'M12 5v9m0 4v.5',
  play:'M7 4v16l13-8z',
  repeat:'M20 5v6h-6M4 19v-6h6M5 8a8 8 0 0 1 15 3M4 13a8 8 0 0 0 15 3',
  undo:'M3 4v7h7M3 11a9 9 0 1 1 3 8',
  shield:'m12 2 8 3v6q0 7-8 11-8-4-8-11V5zM8 11l3 3 5-5',
  chip:'M5 5h14v14H5zM9 5V2m6 3V2M9 22v-3m6 3v-3M5 9H2m3 6H2m20-6h-3m3 6h-3M9 9h6v6H9z',
  bolt:'M13 2 4 14h7L10 22l10-13h-8z',
  down:'m6 9 6 6 6-6',
  up:'m6 15 6-6 6 6',
  close:'M6 6l12 12M6 18 18 6',
  equality:'M4 9h16M4 15h16'
}
export function icon(name, size=16) {
  return `<svg aria-hidden="true" width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.85" stroke-linecap="round" stroke-linejoin="round"><path d="${paths[name]}"/></svg>`
}
export function opt(options, selected) {
  return options.map(([k,v])=>`<option value="${esc(k)}"${String(k)===String(selected)?' selected':''}>${esc(v)}</option>`).join('')
}
export const positive = q => q!=='0' && !q.startsWith('-')
export function pct(x) {
  const [a,b='1']=String(x).split('/'), n=BigInt(a)*100n, d=BigInt(b)
  if (n%d===0n) return (n/d)+'%'
  if ((100n*n)%d===0n) return String(Number(100n*n/d)/100)+'%'
  return x
}
export const type = (s,i) => s.kind==='forecast'?pct(s.types[i]):s.types[i]
export const point = q => `${q} ${q==='1'?'point':'points'}`
export const modelName = m => m==='qwen3:4b-instruct'?'Qwen3 4B':m==='qwen3:0.6b'?'Qwen3 0.6B':m
export const api = async (path, data, signal) => {
  const res = await fetch('/api/'+path,data?{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data),signal}:{signal})
  if (!res.headers.get('content-type')?.includes('application/json')) throw new Error('The checker did not respond. Please retry.')
  const body = await res.json()
  if (!res.ok) throw new Error(body.error)
  return body
}
let timer
export function toast(text) {
  clearTimeout(timer)
  $('toast').textContent = text
  $('toast').hidden = false
  timer = setTimeout(()=> $('toast').hidden = true, 3400)
}
export function save(name, value) {
  const a = document.createElement('a')
  a.href = URL.createObjectURL(new Blob([value],{type:name.endsWith('json')?'application/json':'text/plain'}))
  a.download = name
  a.click()
  setTimeout(()=>URL.revokeObjectURL(a.href),1000)
}
export const ref = (path, label) => `<a target="_blank" rel="noopener" href="https://github.com/isaacentebi/mechanism-design-lean/blob/main/${path}">${label} ↗</a>`
