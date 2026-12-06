import os,json,urllib.request as U
I=1e9
D=((7,0),(9,1),(-9,2),(-7,3))
JM=[0xfcfcfcfcfcfc,0x3f3f3f3f3f3f,0xfcfcfcfcfcfc0000,0x3f3f3f3f3f3f0000]
SM=[0xfefefefefefefe,0x7f7f7f7f7f7f7f,0xfefefefefefefe00,0x7f7f7f7f7f7f7f00]
PM=[0]*64;KMg=[0]*64
for q in range(64):r=q>>3;c=min(q&7,7-q&7);PM[q]=100+r*r+2*c;KMg[q]=263+2*c
TVM=[PM,KMg,PM[::-1],KMg]
B=[0]*4;SD=1;NC=MG=OCC=ND=BD=NT=0;US=[];TT={};HH=[0]*4096;KL=[0]*99
def dfs(st,sq,kg,tk,oc,ee,caps):
 n=len(caps)
 for e,d in D:
  ld=sq+2*e
  if JM[d]>>sq&1 and(kg or(d<2)==(SD>0))and not oc>>ld&1 and ee&(mb:=1<<sq+e):
   t2=tk|mb
   if not kg and(ld>>3)%7==0:caps.append(st|ld<<6|t2<<12)
   else:dfs(st,ld,kg,t2,oc^mb^(1<<sq)^(1<<ld),ee&~mb,caps)
 if len(caps)==n and tk:caps.append(st|sq<<6|tk<<12)
def G():
 en=B[1+SD]|B[2+SD];occ=OCC;men=B[1-SD];kng=B[2-SD];cp=0;ms=[];md=((7,0),(9,1))if SD>0 else((-9,2),(-7,3));sh=lambda x,e:x<<e if e>0 else x>>-e
 for pc,ds in((men,md),(kng,D)):
  for e,d in ds:
   cp|=sh(sh(sh(pc&JM[d],e)&en,e)&~occ,-2*e)
   t=sh(pc&SM[d],e)&~occ
   while t:
    l=t&-t;q=l.bit_length()-1;ms.append(q-e|q<<6);t^=l
 if cp:
  caps=[];x=cp
  while x:
   l=x&-x;q=l.bit_length()-1;dfs(q,q,kng>>q&1,0,occ,en,caps);x^=l
  return caps
 return ms
def MK(m):
 global SD,NC,MG,OCC;US.append((B[:],MG,NC,SD,OCC));fr=m&63;to=m>>6&63;tk=m>>12;mi=1-SD;pi=2-mi
 ui=mi+(B[mi+1]>>fr&1);vi=ui+(ui==mi and(to>>3)%7==0)
 B[ui]^=1<<fr;MG-=SD*TVM[ui][fr]
 while tk:
  l=tk&-tk;c=l.bit_length()-1;t=pi+(B[pi+1]>>c&1);B[t]^=1<<c;MG+=SD*TVM[t][c];tk^=l
 B[vi]^=1<<to;MG+=SD*TVM[vi][to];OCC^=(1<<fr)|(1<<to)|(m>>12);SD=-SD;NC=(NC+1)*(m>>12==0)
def UM():
 global SD,NC,MG,OCC;b,MG,NC,SD,OCC=US.pop();B[:]=b
def E():
 v=MG+8*((((B[0]&SM[0])<<7|(B[0]&SM[1])<<9)&~OCC).bit_count()-(((B[2]&SM[2])>>9|(B[2]&SM[3])>>7)&~OCC).bit_count())
 if NC>14:v=v*(40-NC)//26
 return v*SD
def S(d,al,be,ply):
 global ND,SD,NC;ND+=1
 if ND>BD:1/0
 if NC>=40:return 0
 key=(B[0]*999983^B[1]*999979^B[2]*999961^B[3]*999953^NC*97^(SD>0))*2654435761;ed,es,tm,fl=TT.get(key,(-99,0,0,0))
 if ed>=d and(fl==0 or fl==1+(es<=al)and fl==2-(es>=be)):return es
 ms=G()
 if not ms:return ply-10**5
 if d>2 and ms[0]>>12==0 and be<90000 and OCC.bit_count()>9:
  SD=-SD;NC+=1;v=-S(d-3,-be,-be+1,ply+1);SD=-SD;NC-=1
  if v>=be:TT[key]=(d,v,0,1);return v
 if d<1 and ms[0]>>12==0:return E()
 ms.sort(key=lambda m:-(3e7 if m==tm else 3e6+(m>>12) if m>>12 else 2e6 if m==KL[ply] else HH[m&4095]>>2))
 bs=-I;bm=ms[0];a=al
 for i,m in enumerate(ms):
  MK(m)
  if i==0:v=-S(d-1,-be,-a,ply+1)
  else:
   rd=(1+(d>4 and i>6))if d>2 and i>2 and m>>12==0 and((m>>9)&7)%7 else 0
   v=-S(d-1-rd,-a-1,-a,ply+1)
   if v>a and rd:v=-S(d-1,-a-1,-a,ply+1)
   if v>a and v<be:v=-S(d-1,-be,-a,ply+1)
  UM()
  if v>bs:bs,bm=v,m
  a=max(a,v)
  if a>=be:
   if m>>12==0:HH[m&4095]+=d*d;KL[ply]=m
   break
 TT[key]=(d,bs,bm,(bs>=be)+2*(bs<=al))
 return bs
def C(pos,legal,game,mno):
 global ND,BD,NT,SD,NC,MG,OCC;pt=pos.split();B[:]=[0]*4;SD=1-2*(pt[1]!='b');NC=int(pt[2]);MG=OCC=0
 for i,c in enumerate(pt[0]):
  if c!='.':
   t='bBwW'.index(c);q=i*2+(i//4)%2;sg=1-2*(t>1);B[t]^=1<<q;MG+=sg*TVM[t][q];OCC|=1<<q
 LM={}
 if not mno:TT.clear();HH[:]=[0]*4096
 for tx in legal:
  sq=[ord(b)*8+ord(a)-489 for a,b in zip(tx[::2],tx[1::2])];LM[sq[0]|sq[-1]<<6|sum(1<<(a2+b2)//2 for a2,b2 in zip(sq,sq[1:])if abs(b2-a2)>9)<<12]=tx
 ms=[m for m in G()if m in LM]
 if len(ms)==1:return LM[ms[0]],0
 BD=max(3e3,min(12e4,(25e6-NT)//max(1,27e2-110*game-mno)*(10+len(ms))//18));ND=0;od=ms;bm=ms[0]
 try:
  for d in range(4,21,2):
   rs=[]
   for m in od:
    MK(m);rs.append((S(d-1,-I,I,1),m));UM()
   rs.sort();bm=rs[0][1];od=[m for _,m in rs]
   if ND>BD//2:break
 except:pass
 NT+=ND;return LM[bm],0
URL=os.environ["MAKEFUN_ENV_URL"]
def PO(p,b):return json.load(U.urlopen(URL+p,json.dumps(b).encode()))
def main():
 cur=mno=0
 while 1:
  a=PO("/game",{})
  if a["status"]=="done":break
  g=a["game"]
  if g!=cur:cur=g;mno=0
  try:mv,sc=C(a["position"],a["legal_moves"],g,mno)
  except:mv,sc=a["legal_moves"][0],0
  PO("/move",{"game":g,"move":mv})
  mno+=1
if __name__=="__main__":main()
