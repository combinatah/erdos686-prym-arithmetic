\\ Reproduction script for the externally reported Thue table.
\\ Run: gp -q check_thue.gp
\\ Not executed in the review environment (PARI/GP unavailable).
{
  T=thueinit(x^3-4,1);
  ds=divisors(60);
  expected=[[[1,0]],[],[[-1,-1]],[[0,-1],[2,1]],[[-3,-2],[1,-1]],[],[],[[2,-1],[8,5]],[],[],[],[[4,1]]];
  if(ds!=[1,2,3,4,5,6,10,12,15,20,30,60],error("unexpected divisor list"));
  for(i=1,#ds,
    c=ds[i];
    S=thue(T,c);
    if(Set(S)!=Set(expected[i]),error("unexpected Thue table at c=",c));
    print(c," ",S);
  );
  print("Positive divisors checked; negative divisors follow by sign symmetry.");
}
quit
