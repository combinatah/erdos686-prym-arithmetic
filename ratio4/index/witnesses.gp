\\ PARI/GP 2.17.4. Arithmetic helpers adapted from T. Julsgaard (MIT).
\\ See ../LICENSE-Julsgaard and README.md.
default(recover,0);
require(ok,msg)=if(!ok,error(msg));
jac_add(g,P,Q) = {
    my([U,V]=P,[S,T]=Q);
    if(poldegree(U)==0,return(Q));
    if(poldegree(S)==0,return(P));
    my([a,b,d]=gcdext(U,S),[c,e0,e]=gcdext(d,V+T));
    my(lead=pollead(e));
    e/=lead; c/=lead; e0/=lead;
    my(A=U*S/e^2, B=lift(Mod((c*a*U*T+c*b*S*V+e0*(V*T+g))/e,A)));
    while(poldegree(A)>2,
        A=(g-B^2)/A; A/=pollead(A);
        B=lift(Mod(-B,A));
    );
    if(poldegree(A)==0,[1,0],[A,B]);
};
jac_neg(P) = [P[1],-P[2]];
jac_mul(g,P,n) = {
    my(Q = [1,0]);
    while(n > 0,
        if(n%2,Q=jac_add(g,Q,P));
        n \= 2;
        if(n,P=jac_add(g,P,P));
    );
    Q;
};
jac_point_odd(t,z,r,l) = if(t==r,[1,0],[x-l/(t-r),l^2*z/(t-r)^3]);

jac_monic_model(f, root) = {
    my(leading=subst(deriv(f,x),x,root));
    [x^5+Polrev(vector(5,i,my(j=7-i);subst(derivn(f,j,x)/j!,x,root)*leading^(j-2)),x),leading];
};

kummer_polarized_f(f,s,p) = {
    my(c=vector(7,i,polcoef(f,i-1,x)));
    2*c[1]+c[2]*s+2*c[3]*p+c[4]*s*p+2*c[5]*p^2+c[6]*s*p^2+2*c[7]*p^3;
};
kummer_finite_pair(f,r,l,D) = {
    my([U,V]=D);
    require(poldegree(U)==2 && polcoef(U,0)!=0,"expected two finite original abscissae");
    my(u=Mod(x,U),T=r+l/u,Z=l*V/u^3);
    my(s=trace(T),p=norm(T),separation=s^2-4*p);
    require(separation!=0,"expected distinct original abscissae");
    my(coordinates=apply(lift,[1,s,p,(kummer_polarized_f(f,s,p)-2*norm(Z))/separation]));
    require(#select(v->poldegree(v,y)>0,coordinates)==0,"nonrational Kummer coordinates");
    apply(v->polcoef(v,0,y),coordinates);
};
kummer_primitive(coordinates) = {
    my(integers=denominator(coordinates)*coordinates);
    integers/content(integers);
};
makebasis(f) = {
 my(r=Mod(y,subst(f,x,y)/9),[g,l]=jac_monic_model(f,r),base=[x,3*l^2],neg=jac_neg(base));
 my(G=apply(t->my(z);require(issquare(subst(f,x,t),&z),"bad");jac_add(g,jac_point_odd(t,abs(z),r,l),neg),[1,-38/5,-34/5,-1]));
 [g,base,concat(G,[jac_add(g,neg,neg)])];
};
four_sextic=9*x^6+64*x^5-200*x^3+64*x+144;
{my(f=four_sextic,[g,base,G]=makebasis(f),r=Mod(y,subst(f,x,y)/9),l=subst(deriv(f,x),x,r));
require(polisirreducible(Mod(1,7)*f),"bad irreducibility witness");
require(poldisc(f)==2^34*3^6*5^7*139*349,"bad discriminant");
for(i=1,2,
    my(p=[139,349][i],a=[-100,-109][i]);
    require(poldegree(gcd(Mod(1,p)*f,Mod(1,p)*deriv(f,x)))==1 && subst(f,x,a)%p==0 && subst(deriv(f,x),x,a)%p==0,"bad node");
);
my(change=[-1,0,-1,2,-6;0,0,0,0,1;0,1,-1,1,-1;-1,2,-4,3,-6;1,-1,2,-2,4]);
require(abs(matdet(change))==1,"the changes must preserve the subgroup");
my(basis=vector(5,i,
    my(D=[1,0]);
    for(j=1,5,
        my(c=change[j,i],T=jac_mul(g,G[j],abs(c)));
        D=jac_add(g,D,if(c<0,jac_neg(T),T));
    );
    D;
));
for(i=1,5,for(j=i,5,
    my(D=if(i==j,basis[i],jac_add(g,basis[i],basis[j])));
    print([i,j,kummer_primitive(kummer_finite_pair(f,r,l,D))]);
));
my(rows=[[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[-1,1,1,-1,0],[0,0,0,0,1],[-1,1,0,0,0],[0,0,0,1,0],[0,-1,0,1,0],[-1,0,1,0,0]]);
for(i=1,#rows,
    my(v=rows[i],D=[1,0]);
    for(j=1,5,
        my(c=v[j],T=jac_mul(g,basis[j],abs(c)));
        D=jac_add(g,D,if(c<0,jac_neg(T),T));
    );
    print([v,kummer_primitive(kummer_finite_pair(f,r,l,jac_mul(g,D,4)))]);
);
my(C=[0,1,1,0,0;0,-2,-1,-1,-1;-2,1,0,-1,0;0,1,0,0,1;2,0,1,1,1]);
my(O=jac_point_odd(4,-300,r,l));
my(points=[[-20,19308],[-20,-19308],[-2,12],[-1,15],[1,9]]);
require(subst(f,x,4)==300^2,"base point");
for(i=1,5,
    my(pt=points[i]);
    require(subst(f,x,pt[1])==pt[2]^2,"invalid point");
    my(D=jac_add(g,jac_point_odd(pt[1],pt[2],r,l),jac_neg(O)));
    for(j=1,5,
        my(c=C[j,i],T=jac_mul(g,basis[j],abs(c)));
        D=jac_add(g,D,if(c>0,jac_neg(T),T));
    );
    require(D==[1,0],"original divisor relation");
);
my(A=-x^3+112*x^2-248*x+164);
require(9*f-A^2==80*(x-4)*(x+20)*(x-1)^2*(x-2)^2,"factorization");
require(apply(t->subst(A,x,t),[-20,4,1,2])==3*[19308,300,9,36],"ordinates");
my(H=jac_neg(jac_add(g,jac_point_odd(1,9,r,l),jac_point_odd(2,36,r,l))));
require(H==jac_add(g,basis[5],jac_neg(basis[3])),"halving");
require(matdet(C)==2,"determinant");
C[,1]=C[,1]/2;
require(denominator(C)==1 && matdet(C)==1,"basis correction");
print([2,1]);}
