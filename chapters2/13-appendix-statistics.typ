#import "../setup.typ": definition, axiom, theorem, lemma, corollary, example, remark, proof, eqref, appendix-count, term-meta

#appendix-count.update(1)

#heading(numbering: none)[付録A　第2章の補題と定理の証明]

この付録では、第 2 章で述べた補題の主張を再掲し、その証明を章の順に与える。証明は前巻で整えた期待値と分散の性質、すなわち期待値の線形性、独立性による分散の加法性のみを使う。

#heading(level: 2, numbering: none)[A.1　標本平均の期待値と分散]

@lem-mean（標本平均の期待値と分散）。標本平均は
$ E[overline(X)] = mu, quad V[overline(X)] = sigma^2 / n $
を満たす。
#proof[
  標本平均の定義 $overline(X) = 1\/n sum_(t=1)^n X_t$ に期待値の線形性（前巻第 3 章）を適用すると
  $ E[overline(X)] = E[1/n sum_(t=1)^n X_t] = 1/n sum_(t=1)^n E[X_t] = 1/n dot.c n mu = mu $
  である。ここで各 $X_t$ の期待値が共通に $mu$ であることを用いた。

  分散については、まず定数倍の分散の性質（前巻第 3 章）より
  $ V[overline(X)] = V[1/n sum_(t=1)^n X_t] = 1/n^2 V[sum_(t=1)^n X_t] $
  である。観測は互いに独立であるから、異なる観測の共分散は $0$ であり、前巻第 3 章の分散の加法性より
  $ V[sum_(t=1)^n X_t] = sum_(t=1)^n V[X_t] = n sigma^2 $
  である。したがって
  $ V[overline(X)] = 1/n^2 dot.c n sigma^2 = sigma^2 / n $
  を得る。
]

#heading(level: 2, numbering: none)[A.2　標本分散の不偏性]

@lem-var-unbias（標本分散の不偏性）。$n >= 2$ のとき、標本分散は
$ E[S^2] = sigma^2 $
を満たす。
#proof[
  証明の準備として、次の恒等式を示す。
  $ sum_(t=1)^n (X_t - overline(X))^2 = sum_(t=1)^n (X_t - mu)^2 - n (overline(X) - mu)^2 $ <eq-ss-decomp>
  各項を $X_t - mu = (X_t - overline(X)) + (overline(X) - mu)$ と分けて展開すると
  $ sum_(t=1)^n (X_t - mu)^2 &= sum_(t=1)^n [(X_t - overline(X)) + (overline(X) - mu)]^2 \
    &= sum_(t=1)^n (X_t - overline(X))^2 + 2 (overline(X) - mu) sum_(t=1)^n (X_t - overline(X)) + n (overline(X) - mu)^2 $
  である。中央の項の和の部分は
  $ sum_(t=1)^n (X_t - overline(X)) = sum_(t=1)^n X_t - n overline(X) = n overline(X) - n overline(X) = 0 $
  であるから消え、@eq-ss-decomp が得られる。

  @eq-ss-decomp の両辺の期待値を取る。第 1 項は期待値の線形性と $E[(X_t - mu)^2] = V[X_t] = sigma^2$ より
  $ E[sum_(t=1)^n (X_t - mu)^2] = sum_(t=1)^n E[(X_t - mu)^2] = n sigma^2 $
  である。第 2 項は $overline(X) - mu$ の期待値が $0$ であることから、期待値は分散そのものであり、A.1 の結果 $V[overline(X)] = sigma^2\/n$ より
  $ E[n (overline(X) - mu)^2] = n V[overline(X)] = n dot.c sigma^2 / n = sigma^2 $
  である。したがって
  $ E[sum_(t=1)^n (X_t - overline(X))^2] = n sigma^2 - sigma^2 = (n - 1) sigma^2 $
  であり、標本分散の定義 $S^2 = 1\/(n - 1) sum_(t=1)^n (X_t - overline(X))^2$ の両辺の期待値を取ると
  $ E[S^2] = 1/(n - 1) dot.c (n - 1) sigma^2 = sigma^2 $
  を得る。
]

分母を $n - 1$ にする理由がこの証明から読み取れる。標本平均は標本から計算される量であり、偏差 $X_t - overline(X)$ は $overline(X)$ を通じて互いに縛られている。そのため偏差の2乗和の期待値は $n sigma^2$ ではなく $(n - 1) sigma^2$ に縮む。この縮みをちょうど戻すのが $n - 1$ という分母である。
