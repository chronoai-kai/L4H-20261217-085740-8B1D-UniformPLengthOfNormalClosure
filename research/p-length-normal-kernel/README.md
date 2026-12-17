# One $p$-factor for a powerfully embedded subgroup

Let $G$ be a finite $p$-soluble group, $P$ a Sylow $p$-subgroup,
and $A\trianglelefteq P$ a powerfully embedded subgroup. The normal
closure of $A$ has $p$-length at most one, independently of its
exponent. This applies in particular when $A$ lies in the center
of $P$, since $[A,P]=1$.

Moravec’s Proposition 4.2 puts $A$ inside
$M=O_{p',p}(G)$. The subgroup $M$ is normal in $G$ and has normal
subgroup $R=O_{p'}(G)$ of order prime to $p$ and $p$-power index
in $M$. Thus $K=\langle A^G\rangle$ lies in $M$. Intersecting with
$R$ gives a normal subgroup of $K$ of order prime to $p$.
The quotient embeds in $M/R$ and has $p$-power order. The
resulting descending series gives at most one factor whose
order is divisible by $p$.

NormalKernel.lean verifies the subgroup and chain arguments
for the frozen definition of pLengthAtMost, including cases
in which a repeated term is omitted. It passed Lean 4.35.0
with lean --trust=0 and the pinned Mathlib revision. The
axiom audit lists propext, Classical.choice, and Quot.sound.
The application of Moravec’s containment is the written
argument above.

For a case with nonnormal $P$, take $p=2$, $G=S_3$, and
$A=P=\langle(12)\rangle$. The transpositions form one conjugacy
class and generate $S_3$, so the closure is $S_3$. The subgroup
$A_3$ has order three and index two. Its chain gives one
2-factor, and the even order of $S_3$ forces at least one.

Kourovka 21.64 permits any normal subgroup of $P$. A uniform
bound in terms of exponent alone remains open in the work
checked here.

This formalization and source comparison were developed in
Codex using GPT-6 and are shared under CC BY 4.0.

[Moravec, Proposition 4.2](https://arxiv.org/pdf/2410.15348v1#page=4) · [Kourovka 21.64](https://arxiv.org/html/1401.0300v52#p1290.1) · [Prior boundary results](https://github.com/lean4human/L4H-20261217-085740-8B1D-UniformPLengthOfNormalClosure/issues/2)
