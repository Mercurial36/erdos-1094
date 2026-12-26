const primes=[]
for(let p=2;p<=10000;p++) if(primes.every(d=>p%d)) primes.push(p)
function caps(k){
 const out=[]
 for(let r=0;r<k;r++){
   let a=1n
   for(const p of primes){
     if(p>k)break
     for(let m=p;m<=k && r%m>=k%m;m*=p)a*=BigInt(p)
   }
   if(a%BigInt(k))throw Error()
   out.push({r,a})
 }
 return out.sort((x,y)=>x.a>y.a?-1:x.a<y.a?1:0)
}


function column(k){
const P=k===210?223:211, Q=k<205?103:107
const M=(k+1)*P*Q, K=BigInt(k), B=BigInt(M)
if(!primes.includes(P)||!primes.includes(Q)||M*M>=2**53)throw Error()
// Below kP the extra prime P is not guaranteed eligible.
for(let n=2*k;n<k*P;n++){
 let ok=false
 for(const p of primes){
   if(p>k) break
   for(let m=p;m<=n;m*=p) if(n%m<k%m){ok=true;break}
   if(ok)break
 }
 if(!ok)throw Error('small survivor '+n)
}
const inv=new Int32Array(M)
function inverse(i){if(inv[i])return inv[i]
 let a=i,b=M,u=1,v=0
 while(b){let q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}
 if(a!==1)throw Error();return inv[i]=(u%M+M)%M
}
const clocks=[]
for(const p of primes){
   if(p>k)break
   for(let m=p;m<=k*k;m*=p)clocks.push([m,k%m])
}
clocks.sort(([m,b],[n,c])=>c/n-b/m)
let count=0n,joined=0,checked=0
function expand(xs,p,e){
 const l=xs.length
 for(let i=0;i<l;i++){
   let a=xs[i]
   for(let j=0;j<e;j++){a*=p;xs.push(a)}
 }
}
for(const {r,a} of caps(k)){
 let d=a/K,L=[1n],R=[1n]
 for(const pi of primes){
   if(pi>k)break
   const p=BigInt(pi)
   let e=0
   while(d%p===0n){d/=p;e++}
   if(e)expand(M%pi===0||R.length<L.length*6?R:L,p,e)
 }
 if(d!==1n)throw Error()
 count+=BigInt(L.length)*BigInt(R.length)
 const buckets=new Map()
 for(const y of R){let j=Number(y%B);if(!buckets.has(j))buckets.set(j,[]);buckets.get(j).push(y)}
 const R0=BigInt(r)
 // Simultaneous constraints for k+1, P and Q.
 const keys=[]
 for(let n=k;n<M;n+=k+1)if(n%P>=k && n%Q>=k%Q)keys.push((n-r+M)%M)
 if(keys.length!==(P-k)*(Q-k%Q))throw Error()
 for(const x of L){
   const u=inverse(Number(x*K%B))
   if(!u)throw Error()
   for(const key of keys){
     const ys=buckets.get(u*key%M)
     if(!ys)continue
     outer:for(const y of ys){
       joined++
       const n=K*x*y+R0
       if(n<K*BigInt(P))continue
       checked++
       for(const [m,b] of clocks)if(n%BigInt(m)<b)continue outer
       throw Error('unresolved '+n)
     }
   }
 }
}
console.log({k,count,joined,checked})
}
for(let k=201;k<=210;k++)column(k)
