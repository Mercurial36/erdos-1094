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

// Search all n >= 2^bits via the complementary divisor t=M/(n-r).
function certify(k,bits){
 const L=1n<<BigInt(bits)
 const clocks=[]
 for(const p of primes){
   if(p>k)break
   for(let m=p;m<=k*k;m*=p)clocks.push([m,k%m])
 }
 clocks.sort(([a,b],[c,d])=>d/c-b/a)
 let tested=0, active=0
 for(const {a,r} of caps(k)){
   const R=BigInt(r), K=BigInt(k)
   if(a+R<L) continue
   active++
   const limit=a/(L-R)
   const fac=primes.filter(p=>p<=k && (a/K)%BigInt(p)===0n).map(BigInt)
   function visit(t,i){
     tested++
     const n=a/t+R
     let pass=true
     for(const [m,b] of clocks)if(n%BigInt(m)<b){pass=false;break}
     if(pass)throw Error('unresolved '+n+' k='+k)
     for(let j=i;j<fac.length;j++){
       const v=t*fac[j]
       if(v>limit)break
       if((a/K)%v===0n)visit(v,j)
     }
   }
   visit(1n,0)
 }
 console.log({k,bits,active,tested})
}
for(const [k,bits] of [[211,184],[256,228],[512,486],[1024,1001],[2026,2000]])certify(k,bits)
