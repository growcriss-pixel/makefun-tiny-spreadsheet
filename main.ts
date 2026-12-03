import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,F=Math.floor,mn=Math.min,mx=Math.max;
const E=c=>({e:c}),isE=v=>!!v?.e,fin=x=>isFinite(x)?x:NU;
const[DV,VA,RF,NM,NA,NU,CI]=['#DIV/0!','#VALUE!','#REF!','#NAME?','#N/A','#NUM!','#CIRC!'].map(E);
const TR=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y;
const tk=s=>{const o=[];let a=0;while(s.slice(a).trim()){TR.lastIndex=a;const m=TR.exec(s);a=TR.lastIndex;let j=1;while(m[j]===undefined)j++;o.push(['nsrwo'[j-1],j===1?+m[1]:j===2?m[2].slice(1,-1).replaceAll('""','"'):j===3?m[3].replaceAll('$',''):j===4?m[4].toUpperCase():m[5]])}return o};
const ps=s=>{const t=tk(s);let i=0;const op=v=>t[i]?.[1]===v&&t[i][0]=='o',co=x=>[x.charCodeAt(0)-64,+x.slice(1)];
const bin=(nx,ops)=>()=>{let a=nx();while(t[i]?.[0]=='o'&&ops.includes(t[i][1]))a=['b',t[i++][1],a,nx()];return a};
const pr=()=>{const x=t[i++];if('ns'.includes(x[0]))return['l',x[1]];
if(x[0]=='r'){const[p,q]=x[1].split(':'),a=co(p);if(q===undefined)return['c',a[0],a[1]];const b=co(q);return['g',mn(a[0],b[0]),mn(a[1],b[1]),mx(a[0],b[0]),mx(a[1],b[1])]}
if(x[0]=='w'){if(op('(')){i++;const g=[];if(!op(')')){g.push(cm());while(op(',')){i++;g.push(cm())}}i++;return['f',x[1],g]}return x[1]==='TRUE'||x[1]==='FALSE'?['l',x[1]==='TRUE']:['x']}
const e=cm();i++;return e};
const un=()=>op('-')||op('+')?['u',t[i++][1],un()]:pr();
const pc=()=>{let a=un();while(op('%')){i++;a=['p',a]}return a};
const pw=bin(pc,['^']),pd=bin(pw,['*','/']),sm=bin(pd,['+','-']),ct=bin(sm,['&']),cm=bin(ct,['=','<>','<','>','<=','>=']);
return cm()};
const nm=(n,s,g)=>{const k=n[0];k=='c'?s.push(n):k=='g'?g.push(n):k=='b'?(nm(n[2],s,g),nm(n[3],s,g)):k=='u'?nm(n[2],s,g):k=='p'?nm(n[1],s,g):k=='f'&&n[2].forEach(a=>nm(a,s,g))};
const sh=cells=>{
const at=new Map(),K=(c,r)=>r*32+c;
for(const x of cells){x.f=x.t[0]=='=';x.ast=x.f?ps(x.t.slice(1)):0;x.v=x.f?undefined:kn(x.t);at.set(K(x.c,x.r),x)}
const fs=[...at.values()].filter(x=>x.f),dep=new Map();
for(const f of fs){const s=[],g=[],o=new Set();nm(f.ast,s,g);
for(const q of s){const y=at.get(K(q[1],q[2]));y&&y.f&&o.add(y)}
for(const q of g)for(const y of fs)if(y.c>=q[1]&&y.c<=q[3]&&y.r>=q[2]&&y.r<=q[4])o.add(y);
dep.set(f,[...o])}
const circ=new Set();
for(const f of fs){const seen=new Set(),st=[...dep.get(f)];
while(st.length){const y=st.pop();if(y===f){circ.add(f);break}seen.has(y)||(seen.add(y),st.push(...dep.get(y)))}}
const V=(c,r)=>{const x=at.get(K(c,r));if(!x)return null;if(!x.f)return x.v;if(circ.has(x))return CI;
x.v===undefined&&(x.v=(v=>v===null?0:v??VA)(ev(x.ast)));return x.v};
const N=v=>{if(typeof v!=='string')return typeof v==='boolean'?v?1:0:v===null?0:v;const m=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v);return m?m[2]==='%'?+m[1]/100:+m[1]:VA};
const T=v=>{if(typeof v!=='number')return typeof v==='string'?v:v===null?'':v===true?'TRUE':v===false?'FALSE':v;return v===0?'0':''+(+v.toPrecision(15))};
const B=v=>{if(typeof v!=='string')return typeof v==='boolean'?v:v===null?false:typeof v==='number'?v!==0:v;const u=v.toUpperCase();return u==='TRUE'?true:u==='FALSE'?false:VA};
const rk=v=>typeof v==='number'?0:typeof v==='string'?1:2;
const R=(a,b)=>{const d=v=>[0,'',false][rk(v)];if(a===null)a=d(b);if(b===null)b=d(a);
const ra=rk(a),rb=rk(b);if(ra!==rb)return ra<rb?-1:1;
const x=ra===1?a.toLowerCase():+a,y=ra===1?b.toLowerCase():+b;return x<y?-1:x>y?1:0};
const rc=n=>n[0]==='g'?n:n[0]==='c'?['g',n[1],n[2],n[1],n[2]]:null;
const C=q=>{const o=[];for(let r=q[2];r<=q[4];r++)for(let c=q[1];c<=q[3];c++)o.push(V(c,r));return o};
const M=g=>{const o=[];for(const a of g){const q=rc(a);
if(q){for(const v of C(q)){if(isE(v))return v;if(typeof v==='number')o.push(v)}}
else{const v=N(ev(a));if(isE(v))return v;o.push(v)}}return o};
const L=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||isE(x)||typeof x!==typeof v)continue;const o=R(x,v);
if(t===0){if(o===0)return k}else if(t===1?o<=0:o>=0)f=k;else break}return f};
const W=v=>isE(v)?v:Math.trunc(v),wn=a=>W(N(ev(a))),A=(g,h)=>{const x=M(g);return isE(x)?x:h(x)};
const S=(g,Lf)=>{const t=T(ev(g[0]));if(isE(t))return t;const n=g[1]?wn(g[1]):1;if(isE(n))return n;if(n<0)return VA;return Lf?t.slice(0,n):n===0?'':t.slice(-n)};
const P=(g,k)=>{let n=N(ev(g[0]));if(isE(n))return n;n=F(n);return cfd(n+EP)[k]};
const FN={
SUM:g=>A(g,x=>fin(x.reduce((a,b)=>a+b,0))),
AVERAGE:g=>A(g,x=>x.length?fin(x.reduce((a,b)=>a+b,0)/x.length):DV),
MIN:g=>A(g,x=>x.length?mn(...x):0),
MAX:g=>A(g,x=>x.length?mx(...x):0),
COUNT:g=>{let n=0;for(const a of g){const q=rc(a);
if(q){for(const v of C(q))if(typeof v==='number')n++;continue}
const v=ev(a);if(v!==null&&!isE(v)&&(typeof v!=='string'||!isE(N(v))))n++}return n},
IF:g=>{const c=B(ev(g[0]));if(isE(c))return c;return c?ev(g[1]):g[2]?ev(g[2]):false},
VLOOKUP:g=>{const v=ev(g[0]);if(isE(v))return v;if(v===null)return NA;const q=rc(g[1]);if(!q)return VA;
const c=wn(g[2]);if(isE(c))return c;const ap=g[3]?B(ev(g[3])):true;if(isE(ap))return ap;
if(c<1)return VA;if(c>q[3]-q[1]+1)return RF;
const k=L(v,C(['g',q[1],q[2],q[1],q[4]]),ap?1:0);return k<0?NA:V(q[1]+c-1,q[2]+k)},
INDEX:g=>{const q=rc(g[0]);if(!q)return VA;
let r=wn(g[1]);if(isE(r))return r;let c=1;
if(g[2]){c=wn(g[2]);if(isE(c))return c}
if(r<1||c<1)return VA;if(r>q[4]-q[2]+1||c>q[3]-q[1]+1)return RF;return V(q[1]+c-1,q[2]+r-1)},
MATCH:g=>{const v=ev(g[0]);if(isE(v))return v;if(v===null)return NA;const q=rc(g[1]);if(!q)return VA;
let t=1;if(g[2]){t=wn(g[2]);if(isE(t))return t;t=Math.sign(t)}
if(q[2]!==q[4]&&q[1]!==q[3])return NA;const k=L(v,C(q),t);return k<0?NA:k+1},
CONCAT:g=>{let s='';for(const a of g){const q=rc(a);for(const v of q?C(q):[ev(a)]){const t=T(v);if(isE(t))return t;s+=t}}return s},
LEFT:g=>S(g,1),RIGHT:g=>S(g,0),
LEN:g=>{const t=T(ev(g[0]));return isE(t)?t:t.length},
DATE:g=>{const p=g.map(wn);if(p.some(isE))return p.find(isE);
const[y,m,d]=p;if(y<1900||y>9999)return NU;const mo=y*12+m-1,yy=F(mo/12);
const s=dfc(yy,mo-yy*12+1,1)+d-1-EP;return s<61||s>2958465?NU:s},
YEAR:g=>P(g,0),MONTH:g=>P(g,1),DAY:g=>P(g,2)};
const ev=n=>{const k=n[0];
if(k=='l')return n[1];
if(k=='c')return V(n[1],n[2]);
if(k=='g')return VA;if(k=='x')return NM;
if(k=='u'){const v=ev(n[2]);if(n[1]=='+')return v;const x=N(v);return isE(x)?x:x===0?0:-x}
if(k=='p'){const x=N(ev(n[1]));return isE(x)?x:x/100}
if(k=='f'){const f=FN[n[1]];return f?f(n[2]):NM}
const o=n[1],a=ev(n[2]),b=ev(n[3]);
if(o=='&'){const s=T(a);if(isE(s))return s;const t=T(b);return isE(t)?t:s+t}
if('=<>'.includes(o[0])){if(isE(a))return a;if(isE(b))return b;const q=R(a,b);
return{'=':q===0,'<>':q!==0,'<':q<0,'>':q>0,'<=':q<=0,'>=':q>=0}[o]}
const x=N(a);if(isE(x))return x;const y=N(b);if(isE(y))return y;
if(o==='/')return y===0?DV:fin(x/y);
if(o!=='^')return fin(o=='+'?x+y:o=='-'?x-y:x*y);
if(x===0&&y===0)return NU;if(x===0&&y<0)return DV;const p=Math.pow(x,y);return isNaN(p)?NU:fin(p)};
return V};
const kn=s=>s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const dfc=(y,m,d)=>{y-=m<3;const e=F(y/400),yo=y-e*400,dy=F((153*(m+(m>2?-3:9))+2)/5)+d-1;return e*146097+yo*365+F(yo/4)-F(yo/100)+dy-719468};
const cfd=z=>{z+=719468;const e=F(z/146097),de=z-e*146097,yo=F((de-F(de/1460)+F(de/36524)-F(de/146096))/365),dy=de-(365*yo+F(yo/4)-F(yo/100)),mp=F((5*dy+2)/153),d=dy-F((153*mp+2)/5)+1,m=mp+(mp<10?3:-9);return[yo+e*400+(m<3?1:0),m,d]};
const EP=-25569;
const fmt=v=>isE(v)?v.e:v===true?'TRUE':v===false?'FALSE':typeof v==='string'?JSON.stringify(v):''+v;
for(const id of readdirSync(I).sort()){
const cells=readFileSync(I+'/'+id+'/workbook.txt','utf8').split('\n').filter(l=>l).map(l=>{const t=l.indexOf('\t'),ref=l.slice(0,t);return{ref,c:ref.charCodeAt(0)-64,r:+ref.slice(1),t:l.slice(t+1)}});
const val=sh(cells);mkdirSync(O+'/'+id,{recursive:true});
writeFileSync(O+'/'+id+'/values.txt',cells.filter(x=>x.f).map(x=>x.ref+'\t'+fmt(val(x.c,x.r))+'\n').join(''))}
