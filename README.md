# Can the bound on the p-length of the normal closure be independent of the prime?

## Original statement

For each integer $e\ge 0$, is there an integer $b\ge 0$ that works for every prime $p$ in the following assertion? Whenever $G$ is a finite $p$-soluble group, $P$ is a Sylow $p$-subgroup of $G$ and $A\trianglelefteq P$ has exponent $p^e$, the normal closure of $A$ in $G$ has $p$-length at most $b$.

## Source or original work

E. I. Khukhro posed both forms of this question in the Kourovka Notebook. González-Sánchez and Spagnuolo recall the Hall–Higman bound in terms of the exponent of the whole Sylow subgroup. Moravec's Theorem 1.2 uses its powerful class.

## Definitions and assumptions

A finite group is $p$-soluble if it has a subnormal series whose factors have order a power of $p$ or coprime to $p$. Its $p$-length is the least number of nontrivial $p$-group factors in such a series. The exponent of $A$ is exactly $p^e$. Normality is required in the Sylow subgroup.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka Notebook Problem 21.64

https://raw.githubusercontent.com/vibemathing/problem-um-kou-21.64-kourovka-notebook-problem-21.64-7e51c3db/7ed9d9bfb4b64c2c02a5802c1aa1cb01dd388240/problem-library/records/canonical-problems.jsonl

File SHA-256: 2380a7f81878929103279c4264e6c2b6510f9ab761903bc8d7b5218ac8b7d247

Kourovka Notebook Problem 21.64, line 1, statement.text, version 1, parenthetical bound in e alone

Is it true that if a normal subgroup $A$ of a Sylow $p$-subgroup of a $p$-soluble finite group $G$ has exponent $p^e$, then the normal closure of $A$ in $G$ has $(p,e)$-bounded (or even $e$-bounded) $p$-length?
