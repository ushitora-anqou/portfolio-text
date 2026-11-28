#import "../setup.typ": definition, axiom, theorem, lemma, corollary, example, remark, proof, eqref, term-meta
#import "@preview/cetz:0.5.2"

= 上乗せの最適性

前巻の主定理は CAPM の六つの公理の下では時価総額加重平均ポートフォリオが最大のシャープレシオを持つことを保証した。公理が崩れている現実の市場ではこの保証は失われ、時価総額加重平均のシャープレシオには改良の余地が残る。この章の課題はその改良の余地をどの量で測り、どれだけ上乗せして取るべきかを定理の形で定めることである。結論を先に述べると、改良の余地は市場と無相関な成分の期待収益率という一つの量に集約され、上乗せの大きさは投資家のリスク許容度から独立な一つの公式で定まる。この章の定理とその系が本書の残りの章で繰り返し使う指針である。

この章の証明では前巻の結果を結果のみを用いて引用する。共分散の線形性と無相関な和の分散の加法性は前巻第 3 章で証明した。正定値行列を用いたコーシー・シュワルツの不等式は前巻第 2 章で証明した。安全資産と最大シャープレシオのポートフォリオへの投資家の配分の分離は前巻第 6 章で証明した。正規分布の性質と中心極限定理は前巻第 3 章で述べた。

== 長短ポートフォリオとアルファ

記号を整える。この章では、資産の収益率はすべて安全資産の金利を引いた超過収益率を表すものとする。超過収益率 $X$ のシャープレシオを
$ "SR"(X) = E[X] / sqrt(V[X]) $
と書く。シャープレシオは正の倍率について不変である。$k > 0$ に対して
$ "SR"(k X) = (k E[X]) / (k sqrt(V[X])) = "SR"(X) $
が成り立ち、さらに2乗
$ "SR"(X)^2 = E[X]^2 / V[X] $
はゼロでない倍率についてすべて不変である。この事実はこの章で繰り返し使う。

#definition[
  危険資産 $n$ 銘柄の重み $(w_1, ..., w_n)$ が
  $ sum_(i=1)^n w_i = 0 $
  を満たすとき、この構成を#term-meta((kana: "ちょうたんポートフォリオ", ja: "長短ポートフォリオ", en: "long-short portfolio"))#strong[長短ポートフォリオ]（long-short portfolio）と呼ぶ。$w_i > 0$ を買い、$w_i < 0$ を売りと読む。買い側の重みの合計が
  $ sum_(w_i > 0) w_i = 1 $
  になるように全体の規模を固定する。これは一般性を失わない。長短ポートフォリオ $F$ の収益率を
  $ R_F = sum_(i=1)^n w_i R_i $ <eq-ls-return>
  と定め、$V[R_F] > 0$ を仮定する。収益率は長辺の名目を $1$ としたときの利得の割合として読む。
]<def-longshort>

重みの総和がゼロであることの意味を確かめておく。安全資産の重みを $w_0$ とすると、投資額がゼロである条件は前巻第 10 章と同じく $w_0 + sum_(i=1)^n w_i = 0$ であり、@eq-ls-return の仮定の下では $w_0 = 0$ である。すなわち買い付けの資金はすべて売り付けで賄われ、正味の投資額はゼロである。この構成の利得率は
$ sum_(i=1)^n w_i (R_i + r_f) + w_0 r_f = sum_(i=1)^n w_i R_i + r_f sum_(i=1)^n w_i = sum_(i=1)^n w_i R_i $
である。第一の等号では超過収益率の定義 $R_i = ("総収益率") - r_f$ を使い、第二の等号では $w_0 = 0$ と重みの総和がゼロであることを使った。長短ポートフォリオの利得率は超過収益率の重み付き和である。

#definition[
  インデックスの超過収益率を $R_M$ とし、$E[R_M] = mu_M > 0$、$sqrt(V[R_M]) = sigma_M > 0$ とする。長短ポートフォリオ $F$ に対して
  $ beta_F = "Cov"[R_F, R_M] / sigma_M^2, quad G_F = R_F - beta_F R_M $
  とおき、
  $ alpha_F = E[G_F], quad sigma_e = sqrt(V[G_F]) > 0, quad "IR"_F = alpha_F / sigma_e $ <eq-ir>
  と定める。$beta_F$ を $F$ の $M$ に対するベータ、$G_F$ を $F$ の $M$ に対する直交成分、$alpha_F$ を $F$ の $M$ に対するアルファ、$"IR"_F$ を $F$ の#term-meta((kana: "じょうほうひりつ", ja: "情報比率", en: "information ratio"))#strong[情報比率]（information ratio）と呼ぶ。
]<def-alpha>

#lemma[
  （直交分解）$G_F$ は $R_M$ と無相関である。さらに
  $ alpha_F = E[R_F] - beta_F mu_M $
  が成り立つ。
]<lem-orth>

#proof[
  共分散の線形性より
  $ "Cov"[G_F, R_M] = "Cov"[R_F - beta_F R_M, R_M] = "Cov"[R_F, R_M] - beta_F "Cov"[R_M, R_M] $
  である。$"Cov"[R_M, R_M] = V[R_M] = sigma_M^2$ であり、$beta_F = "Cov"[R_F, R_M]\/sigma_M^2$ を代入すると
  $ "Cov"[G_F, R_M] = "Cov"[R_F, R_M] - ("Cov"[R_F, R_M]\/sigma_M^2) sigma_M^2 = 0 $
  を得る。期待値の線形性より
  $ E[G_F] = E[R_F] - beta_F E[R_M] = E[R_F] - beta_F mu_M $
  であり、これが $alpha_F$ の定義に一致する。
]

#remark[
  （読み方）$R_F$ が最初から $R_M$ と無相関なら $beta_F = 0$、$G_F = R_F$ であり、$alpha_F = E[R_F]$ である。一般の場合には、$F$ の市場との連動 $beta_F R_M$ を差し引いた残りが $G_F$ であり、その期待値が $alpha_F$ である。インデックスを保有する投資家が $G_F$ を上乗せしても、市場との連動の大きさは変わらない。ベータは組み合わせの中で市場の保有の大きさを調整する役割を持ち、上乗せの良し悪しには現れない。後の @cor-eval がこの読み方を裏付ける。
]

#remark[
  （コスト）実際に長短ポートフォリオを組むには取引コストがかかる。本書では特に断らない限り、$alpha_F$ は実装に要するコストを差し引いた正味の値を表す。コストの定量的な扱いは第 11 章で行う。
]

#remark[
  （裁定との関係）@def-alpha で $sigma_e > 0$ を仮定した理由を確かめておく。$sigma_e = 0$ かつ $alpha_F > 0$ なら、$G_F$ は投資額ゼロで確率 $1$ で正の利得 $alpha_F$ をもたらす。これは前巻第 10 章で定義した裁定である。したがって裁定を許さない市場では残余のない正のアルファは存在せず、持続する $alpha_F > 0$ は必ず $sigma_e > 0$ を伴う。$sigma_e = 0$ かつ $alpha_F = 0$ の長短ポートフォリオは市場の保有を組み替えるだけで、上乗せとしての内容を持たない。前巻の裁定価格理論が禁止するのは残余のないかい離であり、リスクを伴うかい離は禁止しない。これが公理を離れた市場でアルファが観測されうる余地である。
]

== 無相関な成分の最適な上乗せ

#lemma[
  （最適な上乗せ）$X$ を期待値 $mu_X > 0$、標準偏差 $sigma_X > 0$ の超過収益率、$Y$ を $X$ と無相関で期待値 $mu_Y$、標準偏差 $sigma_Y > 0$ の長短ポートフォリオとする。このとき任意の実数 $h$ に対して
  $ ((mu_X + h mu_Y)^2) / (sigma_X^2 + h^2 sigma_Y^2) <= mu_X^2 / sigma_X^2 + mu_Y^2 / sigma_Y^2 $ <eq-tilt-bound>
  が成り立つ。等号は
  $ h^* = (mu_Y sigma_X^2) / (mu_X sigma_Y^2) $ <eq-hstar-lem>
  のとき、かつそのときに限り成立する。
]<lem-tilt>

#proof[
  期待値の線形性と、$X$ と $Y$ が無相関であることによる分散の加法性より
  $ E[X + h Y] = mu_X + h mu_Y, quad V[X + h Y] = V[X] + h^2 V[Y] = sigma_X^2 + h^2 sigma_Y^2 $
  である。ここで $V[h Y] = h^2 V[Y]$ と $"Cov"[X, h Y] = 0$ を用いた。したがって
  $ "SR"(X + h Y)^2 = ((mu_X + h mu_Y)^2) / (sigma_X^2 + h^2 sigma_Y^2) $
  であり、@eq-tilt-bound は
  $ (mu_X + h mu_Y)^2 <= (mu_X^2 / sigma_X^2 + mu_Y^2 / sigma_Y^2)(sigma_X^2 + h^2 sigma_Y^2) $
  と同値である。

  これを前巻第 2 章の拡張されたコーシー・シュワルツの不等式から導く。同不等式は正定値対称行列 $bold(Omega)$ とベクトル $bold(u)$、$bold(v)$ に対して
  $ (bold(u)^T bold(v))^2 <= (bold(u)^T bold(Omega) bold(u)) (bold(v)^T bold(Omega)^(-1) bold(v)) $
  を述べ、等号は $bold(u)$ と $bold(Omega)^(-1) bold(v)$ が平行であるときに限る。$bold(Omega)$ を第 $(1, 1)$ 成分が $1\/sigma_X^2$、第 $(2, 2)$ 成分が $1\/sigma_Y^2$、他の成分が $0$ である $2 times 2$ 行列とすると、対角成分が正なので $bold(Omega)$ は正定値対称である。$bold(u) = (mu_X, mu_Y)$、$bold(v) = (1, h)$ とおくと
  $ bold(u)^T bold(v) = mu_X + h mu_Y $
  $ bold(u)^T bold(Omega) bold(u) = mu_X^2 / sigma_X^2 + mu_Y^2 / sigma_Y^2 $
  $ bold(v)^T bold(Omega)^(-1) bold(v) = sigma_X^2 + h^2 sigma_Y^2 $
  であり、前巻の不等式は求める不等式を与える。

  等号条件を確かめる。$bold(Omega)^(-1) bold(v) = (sigma_X^2, h sigma_Y^2)$ であるから、等号にはある実数 $c$ が存在して
  $ (mu_X, mu_Y) = c (sigma_X^2, h sigma_Y^2) $
  と書けることが必要であり十分である。第一成分より $c = mu_X\/sigma_X^2$ である。第二成分に代入すると
  $ mu_Y = (mu_X / sigma_X^2) h sigma_Y^2 $
  となり、$sigma_Y > 0$ より
  $ h = (mu_Y sigma_X^2) / (mu_X sigma_Y^2) $
  を得る。逆向きにたどれば、この $h$ に対して等号が成立することも確かめられる。$mu_Y = 0$ のときは $h^* = 0$ であり、上界は $X$ 単体で達成される。
]

== 主定理

#theorem[
  （アクティブ運用の分離定理）@def-alpha の設定で、次の二つが成り立つ。

  (i) $R_M$ と $R_F$ の実数係数の組み合わせとして作れるすべての超過収益率の中で、$R_M + h^* G_F$ が最大のシャープレシオを持ち、その値は
  $ "SR"_"max" = sqrt("SR"_M^2 + "IR"_F^2) $ <eq-main-sr>
  で与えられる。ここで上乗せの大きさ $h^*$ は
  $ h^* = (alpha_F sigma_M^2) / (sigma_e^2 mu_M) $ <eq-main-hstar>
  である。

  (ii) 平均分散選好の投資家が安全資産と $M$ と $F$ から選ぶ最適な保有は安全資産と $R_M + h^* G_F$ の二資産の組み合わせに限る。組み合わせの比率は投資家のリスク許容度のみで決まり、上乗せの大きさ $h^*$ はすべての投資家に共通である。
]<thm-main>

#proof[
  (i) まず、$R_M$ と $R_F$ の組み合わせの全体と、$R_M$ と $G_F$ の組み合わせの全体が一致することを確かめる。@lem-orth の定義より $R_F = G_F + beta_F R_M$ であるから、任意の実数の組 $(c, d)$ に対して
  $ c R_M + d R_F = c R_M + d (G_F + beta_F R_M) = (c + d beta_F) R_M + d G_F $
  であり、係数の対応 $(c, d) -> (c + d beta_F, d)$ は全単射である。よりどちらの全体を調べても同じである。

  $R_M$ と $G_F$ の組み合わせ $a R_M + b G_F$ のシャープレシオを評価する。$a != 0$ のとき、シャープレシオの2乗はゼロでない倍率について不変であるから
  $ "SR"(a R_M + b G_F)^2 = "SR"(R_M + (b\/a) G_F)^2 $
  である。@lem-tilt において $X = R_M$、$Y = G_F$、$h = b\/a$ とおく。@lem-orth より $G_F$ は $R_M$ と無相関であり、$E[G_F] = alpha_F$、$sqrt(V[G_F]) = sigma_e$ であるから、@eq-tilt-bound より
  $ "SR"(R_M + (b\/a) G_F)^2 <= "SR"_M^2 + (alpha_F / sigma_e)^2 = "SR"_M^2 + "IR"_F^2 $
  が成り立つ。$a = 0$、$b != 0$ のときは
  $ "SR"(b G_F)^2 = (b^2 alpha_F^2) / (b^2 sigma_e^2) = "IR"_F^2 <= "SR"_M^2 + "IR"_F^2 $
  である。以上より、どの組み合わせのシャープレシオの2乗も $"SR"_M^2 + "IR"_F^2$ 以下である。

  一方、@lem-tilt の等号条件より、$h = h^*$ とした $R_M + h^* G_F$ がこの上界を達成する。@eq-hstar-lem に $mu_Y = alpha_F$、$sigma_Y = sigma_e$ を代入したものが @eq-main-hstar である。上界は $R_M$ 自身が $"SR"_M > 0$ を達成するので実際に最大のシャープレシオは正であり、その2乗の上界の正の平方根が最大値である。これが @eq-main-sr である。

  (ii) 前巻第 6 章の分離定理により、平均分散選好の投資家の危険資産の選択は投資可能なポートフォリオの中で最大のシャープレシオを持つポートフォリオに集約され、残る選択は安全資産との配分だけである。(i) より最大シャープレシオのポートフォリオは $R_M + h^* G_F$ である。配分の比率はリスク許容度が定める（前巻第 4 章・第 6 章）。$h^*$ は @eq-main-hstar のみに現れ、リスク許容度を含まない。したがって $h^*$ はすべての平均分散選好の投資家に共通である。
]

主定理に至る論理の道筋を通しで確認しておく。

+ 長短ポートフォリオから、市場との連動成分 $beta_F R_M$ を差し引いた直交成分 $G_F$ と、その期待値 $alpha_F$ を取り出す（@lem-orth）。
+ 前巻の拡張されたコーシー・シュワルツの不等式により、上乗せの大きさをどのように選んでもシャープレシオの2乗は $"SR"_M^2 + "IR"_F^2$ を超えず、等号を与える大きさが一つの公式で定まる（@lem-tilt）。
+ 組み合わせの全体が $R_M$ と $G_F$ の組み合わせに帰着し、2乗のスケール不変性により上の上界がすべての組み合わせを支配する（@thm-main の (i)）。
+ 前巻の分離定理により、投資家ごとの違いは安全資産との配分にのみ現れ、上乗せの大きさは全員に共通になる（@thm-main の (ii)）。

この定理が前巻の主定理と対をなすことに注目する。前巻の主定理は CAPM の公理の下ではどの長短ポートフォリオも時価総額加重平均のシャープレシオを改善できないと述べた。本書の主定理は改善できるものが与えられたとき、改善の大きさと上乗せの大きさを告げる。アルファがすべてゼロのとき上乗せは不要であり、投資家は時価総額加重平均を持つ。前巻が示したのはこの基準の場合の選択であり、本書が示すのは基準から離脱するときの算術である。離脱の単位はアルファであり、離脱の大きさは情報比率が定める。

上乗せの算術を図で確かめておく。@fig-tilt は @ex-main と同じ数値（$"SR"_M = 0.4$、$"IR"_F = 0.3$）を、横軸に標準偏差、縦軸に超過収益率の期待値を取った平面に描いたものである。原点は安全資産であり、市場 $M$ は $(sigma_M, mu_M) = (15%, 6%)$ にある。上乗せの大きさ $h$ を動かしたときの $R_M + h G_F$ の到達点は $M$ から延びる曲線を描き、原点からの直線の傾きがそのままシャープレシオになる。直線が曲線に接するのが $h = h^*$ による点 $(sigma^*, mu^*) = (18.75%, 9.375%)$ であり、接線の傾きが $"SR"_"max" = 0.5$ である。

#figure(
  cetz.canvas(length: 0.3cm, {
    import cetz.draw: *
    let sm = 15
    let mm = 6
    let al = 1.5
    let se = 5
    let locus = ()
    let n = 70
    for i in range(0, n + 1) {
      let h = 4.4 * i / n
      let s = calc.sqrt(sm * sm + se * se * h * h)
      let m = mm + al * h
      locus.push((s, m))
    }
    line((0, 0), (32, 0), stroke: 0.7pt + black)
    line((0, 0), (0, 16.5), stroke: 0.7pt + black)
    content((32, -0.7), [標準偏差 $sigma$], anchor: "north-east")
    content((0, 16.9), [超過収益率の期待値 $mu$], anchor: "south")
    line((0, 0), (28, 14), stroke: 0.9pt + black)
    line(..locus, stroke: 1.1pt + black)
    circle((sm, mm), radius: 0.22, fill: black)
    line((sm, 0), (sm, mm), stroke: 0.4pt + gray, dash: "dotted")
    line((0, mm), (sm, mm), stroke: 0.4pt + gray, dash: "dotted")
    content((sm, -0.7), [$sigma_M$], anchor: "north")
    content((-0.6, mm), [$mu_M$], anchor: "east")
    let hs = 2.25
    let ss = calc.sqrt(sm * sm + se * se * hs * hs)
    let mstar = mm + al * hs
    circle((ss, mstar), radius: 0.22, fill: black)
    line((ss, 0), (ss, mstar), stroke: 0.4pt + gray, dash: "dotted")
    line((0, mstar), (ss, mstar), stroke: 0.4pt + gray, dash: "dotted")
    content((ss, -0.7), [$sigma^*$], anchor: "north")
    content((-0.6, mstar), [$mu^*$], anchor: "east")
    circle((0, 0), radius: 0.22, fill: black)
    content((-1.6, -0.9), [安全資産], anchor: "north-east")
    line((-1.5, -0.75), (-0.3, -0.25), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((11.2, 3.2), [市場 $M$], anchor: "north-east")
    line((11.35, 3.35), (14.7, 5.75), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((16, 11.4), [接点（$h = h^*$）], anchor: "south-east")
    line((15.8, 11.2), (18.55, 9.6), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((13, 14.0), [最大シャープレシオの直線], anchor: "south")
    line((13.2, 13.8), (19.6, 10.2), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((4, 1.8), [直線の傾き $"SR"_"max" = 0.5$], anchor: "north-west")
    line((3.85, 2.0), (3.6, 1.8), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((26.5, 10.2), [軌跡 $R_M + h G_F$], anchor: "west")
    line((26.3, 10.35), (25.9, 12.15), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
  }),
  caption: [上乗せの軌跡と最大シャープレシオの直線（超過収益率の平面）],
  supplement: [図],
)<fig-tilt>


== 六つの系

主定理が投資家に与える指標を、六つの系として整理する。評価・配分・限界・期間・合成・帰無である。

#corollary[
  （評価）$F$ によるシャープレシオの改善
  $ "SR"_"max"^2 - "SR"_M^2 = "IR"_F^2 $
  は、正味の $alpha_F$ と $sigma_e$ のみを通じて決まる。$F$ のベータ $beta_F$ と、$F$ の期待収益率そのもの $E[R_F]$ は、改善の有無にも大きさにも影響しない。
]<cor-eval>

#proof[
  @eq-main-sr の右辺に現れる $F$ 側の量は $alpha_F$ と $sigma_e$ だけであり、$beta_F$ は現れない。実際、任意の実数 $delta$ に対して、$F$ に借り入れで賄った $delta$ だけのインデックス保有を上乗せした長短ポートフォリオ $F'$ を考える。その収益率は $R_(F') = R_F + delta R_M$ であり
  $ beta_(F') = "Cov"[R_F + delta R_M, R_M] / sigma_M^2 = ("Cov"[R_F, R_M] + delta V[R_M]) / sigma_M^2 = beta_F + delta $
  である。このとき
  $ G_(F') = R_(F') - beta_(F') R_M = (R_F + delta R_M) - (beta_F + delta) R_M = G_F $
  となるから、$F$ と $F'$ は同じ $alpha$、同じ $sigma_e$、したがって同じ改善を与える。一方、期待収益率は @lem-orth の第二の主張を変形して
  $ E[R_F] = alpha_F + beta_F mu_M $
  であり、$beta_F mu_M$ の分だけ $alpha_F$ と食い違う。生の期待収益率が高くても $alpha_F$ が小さい長短ポートフォリオは、改善としての価値を持たない。
]

#corollary[
  （配分）最適な上乗せの大きさは
  $ h^* = (alpha_F / sigma_e^2) (sigma_M^2 / mu_M) = ("IR"_F sigma_M) / ("SR"_M sigma_e) $ <eq-alloc>
  と書き直せる。上乗せしたポートフォリオの $R_M$ からの差 $h^* G_F$ を能動部分と呼び、能動部分の標準偏差を#term-meta((kana: "とらっきんぐえらー", ja: "トラッキングエラー", en: "tracking error"))#strong[トラッキングエラー]（tracking error）と呼ぶ。最適なトラッキングエラーは
  $ tau^* = h^* sigma_e = ("IR"_F / "SR"_M) sigma_M $
  である。
]<cor-alloc>

#proof[
  第一の等号は @eq-main-hstar の分子分母の並べ替えである。第二の等号は $sigma_M^2\/mu_M = sigma_M\/"SR"_M$ を使う。実際
  $ ("IR"_F sigma_M) / ("SR"_M sigma_e) = (alpha_F / sigma_e) (sigma_M / "SR"_M) (1 / sigma_e) = (alpha_F sigma_M^2) / (sigma_e^2 mu_M) $
  であり、@eq-main-hstar に一致する。能動部分 $(R_M + h^* G_F) - R_M = h^* G_F$ の標準偏差は
  $ sqrt(V[h^* G_F]) = |h^*| sigma_e $
  であり、正味の $alpha_F > 0$ のとき $h^* > 0$ であるから $tau^* = h^* sigma_e$ である。@eq-main-hstar を代入すると
  $ tau^* = (alpha_F sigma_M^2) / (sigma_e mu_M) = (alpha_F / sigma_e) (sigma_M^2 / mu_M) = "IR"_F (sigma_M / "SR"_M) $
  を得る。
]

この系の読み方を確かめておく。能動リスクと市場リスクの比は
$ tau^* / sigma_M = "IR"_F / "SR"_M $
である。情報比率が市場のシャープレシオに比べて小さいほど、最適な能動リスクは市場リスクに比べて小さくなる。また上乗せの大きさの公式を $alpha_F$ について読むと、確信の度合い $alpha_F$ が大きいほど、残余リスク $sigma_e$ が小さいほど、上乗せは大きくなる。

#corollary[
  （限界）シャープレシオの改善量は
  $ Delta "SR" = sqrt("SR"_M^2 + "IR"_F^2) - "SR"_M <= ("IR"_F^2) / (2 "SR"_M) $
  を満たす。$"IR"_F << "SR"_M$ のとき右辺の近似は精密であり、改善は $"IR"_F$ の二次の量である。
]<cor-limit>

#proof[
  $x = "IR"_F^2 / "SR"_M^2 >= 0$ とおくと
  $ Delta "SR" = "SR"_M (sqrt(1 + x) - 1) $
  である。任意の $x >= 0$ に対して $sqrt(1 + x) <= 1 + x\/2$ が成り立つ。両辺はゼロ以上であるから2乗して比較すると
  $ (1 + x\/2)^2 = 1 + x + x^2\/4 >= 1 + x $
  となり、主張が従う。等号は $x = 0$ のときに限る。
]

#corollary[
  （期間）正味の $alpha_F > 0$ とする。$G_F$ の毎年の実現値が互いに独立であり、その分布が正規分布に従う（または年数 $T$ が大きく、前巻第 3 章の中心極限定理の近似が使える）とき、$T$ 年の累積収益で $R_M + h^* G_F$ が $R_M$ を上回る確率は
  $ Phi("IR"_F sqrt(T)) $
  である。ここで $Phi(x)$ は、標準正規分布に従う確率変数が $x$ 以下になる確率である。
]<cor-horizon>

#proof[
  $t$ 年目の能動利得は $h^* G_(F, t)$ であり、$M$ の成分は両者で共通であるから、$T$ 年の累積の差は
  $ D_T = h^* sum_(t=1)^T G_(F, t) $
  である。期待値と分散は、期待値の線形性と、独立性による分散の加法性より
  $ E[D_T] = h^* T alpha_F, quad V[D_T] = (h^*)^2 T sigma_e^2 $
  である。$h^* > 0$ であり、$D_T$ は独立な正規分布の和として正規分布に従う（または中心極限定理の近似のもとで正規分布に近い）。標準化した量
  $ (D_T - h^* T alpha_F) / (h^* sigma_e sqrt(T)) $
  は標準正規分布に従う。したがって
  $ P(D_T > 0) = 1 - Phi((0 - h^* T alpha_F) / (h^* sigma_e sqrt(T))) = 1 - Phi(-"IR"_F sqrt(T)) $
  であり、標準正規分布の対称性 $Phi(-x) = 1 - Phi(x)$（前巻第 3 章）により
  $ P(D_T > 0) = Phi("IR"_F sqrt(T)) $
  を得る。
]

$Phi(2) = 0.977$ の値を用いると、97.7% の確率で勝つために要する年数は $T = (2\/"IR"_F)^2$ である。$"IR"_F = 0.2$ なら 100 年、$"IR"_F = 0.3$ なら約 44 年、$"IR"_F = 0.4$ なら 25 年である。単一の長短ポートフォリオに要する年月が投資家の一生を超えうることは本書の結論を左右する事実である。次の系は、複数の長短ポートフォリオの合成がこの年月を縮めることを保証する。

#corollary[
  （合成）$K$ 個の長短ポートフォリオ $F_1, ..., F_K$ の直交成分を $G_1, ..., G_K$、その分散共分散行列を $bold(Sigma)_e$、アルファのベクトルを $bold(alpha) = (alpha_1, ..., alpha_K)$ とする。$bold(Sigma)_e$ は正定値と仮定する。このとき $M$ と $F_1, ..., F_K$ から作れるすべての超過収益率の中での最大シャープレシオは
  $ "SR"_"max" = sqrt("SR"_M^2 + "IR"_"合"^2), quad "IR"_"合"^2 = bold(alpha)^T bold(Sigma)_e^(-1) bold(alpha) $ <eq-combine>
  であり、最大は $R_M + sum_(i=1)^K h_i^* G_i$ で達成される。ここで
  $ bold(h)^* = (sigma_M^2 / mu_M) bold(Sigma)_e^(-1) bold(alpha) $
  である。$G_1, ..., G_K$ が互いに無相関なら $"IR"_"合"^2 = sum_(i=1)^K "IR"_i^2$ である。$K = 2$ で残余相関が $rho < 0$、正味の $alpha_1, alpha_2 > 0$ なら $"IR"_"合"^2 > "IR"_1^2 + "IR"_2^2$ であり、合成は二乗和を上回る。
]<cor-combine>

#proof[
  各 $F_i$ は $R_(F_i) = G_i + beta_i R_M$ と書けるから、@thm-main (i) と同じ係数の対応により、$M$ と $F_1, ..., F_K$ の組み合わせの全体は $M$ と $G_1, ..., G_K$ の組み合わせの全体と一致する。組み合わせ $R_M + sum_(i=1)^K h_i G_i$ のシャープレシオの2乗は
  $ f(bold(h)) = (mu_M + bold(alpha)^T bold(h))^2 / (sigma_M^2 + bold(h)^T bold(Sigma)_e bold(h)) $
  である。以下、$f$ の最大値が @eq-combine の値であることを示す。

  前巻第 2 章の拡張されたコーシー・シュワルツの不等式を $K + 1$ 次元で用いる。$bold(Omega)$ を、第 $(1, 1)$ 成分が $1\/sigma_M^2$、第 $(i+1, j+1)$ 成分が $bold(Sigma)_e^(-1)$、他の成分が $0$ である $(K+1)$ 次正方行列とし、$bold(u) = (mu_M, bold(alpha))$、$bold(v) = (1, bold(h))$ とおく。正定値行列の逆行列は正定値である（線形代数の標準的な結果であり、本書では結果のみを用いる）から、$bold(Omega)$ は正定値対称である。このとき
  $ bold(u)^T bold(v) = mu_M + bold(alpha)^T bold(h) $
  $ bold(u)^T bold(Omega) bold(u) = mu_M^2 / sigma_M^2 + bold(alpha)^T bold(Sigma)_e^(-1) bold(alpha) = "SR"_M^2 + "IR"_"合"^2 $
  $ bold(v)^T bold(Omega)^(-1) bold(v) = sigma_M^2 + bold(h)^T bold(Sigma)_e bold(h) $
  である。前巻の不等式から
  $ (mu_M + bold(alpha)^T bold(h))^2 <= ("SR"_M^2 + "IR"_"合"^2) (sigma_M^2 + bold(h)^T bold(Sigma)_e bold(h)) $
  が成り立ち、両辺を正の数 $sigma_M^2 + bold(h)^T bold(Sigma)_e bold(h)$ で割って
  $ f(bold(h)) <= "SR"_M^2 + "IR"_"合"^2 $
  を得る。

  等号条件を確かめる。前巻の不等式の等号は $bold(u)$ と $bold(Omega)^(-1) bold(v)$ が平行であるときに限る。$bold(Omega)^(-1) bold(v) = (sigma_M^2, bold(Sigma)_e bold(h))$ であるから、ある実数 $c$ が存在して
  $ mu_M = c sigma_M^2, quad bold(alpha) = c bold(Sigma)_e bold(h) $
  と書けることが必要であり十分である。第一の式より $c = mu_M\/sigma_M^2$、第二の式より
  $ bold(h)^* = (1/c) bold(Sigma)_e^(-1) bold(alpha) = (sigma_M^2 / mu_M) bold(Sigma)_e^(-1) bold(alpha) $
  を得る。逆向きにたどれば等号が成立することも確かめられる。

  残余が互いに無相関なら、$bold(Sigma)_e$ は対角行列であり、$bold(Sigma)_e^(-1)$ の第 $(i, i)$ 成分は $1\/sigma_(e i)^2$ であるから
  $ "IR"_"合"^2 = sum_(i=1)^K alpha_i^2 / sigma_(e i)^2 = sum_(i=1)^K "IR"_i^2 $
  となる。$K = 1$ とすれば @thm-main の (i) を回収する。

  最後に $K = 2$ で残余相関が $rho$ の場合を確かめる。$bold(Sigma)_e$ を第 $(1, 1)$ 成分 $sigma_(e 1)^2$、第 $(2, 2)$ 成分 $sigma_(e 2)^2$、第 $(1, 2)$ 成分 $rho sigma_(e 1) sigma_(e 2)$ の行列とすると、$2 times 2$ 行列の逆行列の公式より
  $ bold(Sigma)_e^(-1) = 1 / (sigma_(e 1)^2 sigma_(e 2)^2 (1 - rho^2)) mat(sigma_(e 2)^2, -rho sigma_(e 1) sigma_(e 2); -rho sigma_(e 1) sigma_(e 2), sigma_(e 1)^2) $
  である。したがって
  $ "IR"_"合"^2 = (alpha_1^2 sigma_(e 2)^2 - 2 rho alpha_1 alpha_2 sigma_(e 1) sigma_(e 2) + alpha_2^2 sigma_(e 1)^2) / (sigma_(e 1)^2 sigma_(e 2)^2 (1 - rho^2)) $
  であり、一方
  $ "IR"_1^2 + "IR"_2^2 = (alpha_1^2 sigma_(e 2)^2 + alpha_2^2 sigma_(e 1)^2) / (sigma_(e 1)^2 sigma_(e 2)^2) $
  である。両者の差を計算すると
  $ "IR"_"合"^2 - ("IR"_1^2 + "IR"_2^2) = (rho^2 (alpha_1^2 sigma_(e 2)^2 + alpha_2^2 sigma_(e 1)^2) - 2 rho alpha_1 alpha_2 sigma_(e 1) sigma_(e 2)) / (sigma_(e 1)^2 sigma_(e 2)^2 (1 - rho^2)) $
  である。$rho < 0$、$alpha_1, alpha_2 > 0$、$sigma_(e 1), sigma_(e 2) > 0$ のとき、分子の第一項は非負、第二項 $-2 rho alpha_1 alpha_2 sigma_(e 1) sigma_(e 2)$ は正であるから分子は正であり、分母は $(1 - rho^2) > 0$ より正である。したがって $"IR"_"合"^2 > "IR"_1^2 + "IR"_2^2$ が成り立つ。

  特に $alpha_i = "IR" sigma_(e i)$（情報比率が等しい場合）のとき、分子は $2 "IR"^2 sigma_(e 1)^2 sigma_(e 2)^2 (1 - rho)$、分母は $sigma_(e 1)^2 sigma_(e 2)^2 (1 - rho)(1 + rho)$ となり、約分して
  $ "IR"_"合"^2 = (2 "IR"^2) / (1 + rho) $
  である。
]

@fig-horizon は @cor-horizon の勝率 $Phi("IR" sqrt(T))$ を $"IR" = 0.2, 0.3, 0.4$ の三つについて年数の関数として描いたものである。三つの曲線はいずれも年数 $0$ で勝率 $50%$ から始まって単調に上昇し、97.7% の水平線に達するのは $"IR"$ が大きいほど早い。$"IR" = 0.4$ は @ex-main で見た合成の例に当たり、単一のファクターよりも早く水準線に届く。

#figure(
  cetz.canvas(length: 0.3cm, {
    import cetz.draw: *
    let phi-std(z) = calc.exp(-z * z / 2) / calc.sqrt(2 * calc.pi)
    let cdf-pos(z) = {
      let t = 1 / (1 + 0.2316419 * z)
      let t2 = t * t
      let t3 = t2 * t
      let t4 = t3 * t
      let t5 = t4 * t
      let poly = 0.319381530 * t - 0.356563782 * t2 + 1.781477937 * t3 - 1.821255978 * t4 + 1.330274429 * t5
      1 - phi-std(z) * poly
    }
    let cdf(z) = { if z >= 0 { cdf-pos(z) } else { 1 - cdf-pos(-z) } }
    let x-of(T) = 0.62 * T
    let y-of(p) = (p - 0.5) * 24
    let curve(ir, n) = {
      let pts = ()
      for i in range(0, n + 1) {
        let T = 50 * i / n
        pts.push((x-of(T), y-of(cdf(ir * calc.sqrt(T)))))
      }
      pts
    }
    line((0, 0), (33.5, 0), stroke: 0.7pt + black)
    line((0, 0), (0, 13.6), stroke: 0.7pt + black)
    content((33.5, -1.7), [年数 $T$], anchor: "north-east")
    content((0, 14.0), [勝率 $Phi("IR" sqrt(T))$], anchor: "south")
    for T in (10, 20, 30, 40, 50) {
      line((x-of(T), 0), (x-of(T), -0.25), stroke: 0.7pt + black)
      content((x-of(T), -0.5), [#T], anchor: "north")
    }
    line((0, y-of(0.977)), (31.5, y-of(0.977)), stroke: 0.4pt + gray, dash: "dotted")
    content((1.5, y-of(0.977) + 0.2), [97.7%（$Phi(2)$）], anchor: "south-west")
    line(..curve(0.2, 100), stroke: 0.7pt + black)
    line(..curve(0.3, 100), stroke: 0.7pt + black)
    line(..curve(0.4, 100), stroke: 0.7pt + black)
    content((x-of(50) + 0.4, y-of(cdf(0.2 * calc.sqrt(50)))), [$"IR" = 0.2$], anchor: "west")
    content((x-of(50) + 0.4, y-of(cdf(0.3 * calc.sqrt(50)))), [$"IR" = 0.3$], anchor: "west")
    content((20, 13.1), [$"IR" = 0.4$], anchor: "south")
  }),
  caption: [勝率 $Phi("IR" sqrt(T))$ の三つの曲線],
  supplement: [図],
)<fig-horizon>


#corollary[
  （帰無）正味の $alpha_F = 0$ のとき $h^* = 0$ であり、$R_M$ は $M$ と $F$ から作れるすべての組み合わせの中で最大のシャープレシオを持つ。したがって平均分散選好の投資家の最適な危険資産の保有は $R_M$ である。さらに、CAPM の公理の下では、すべての長短ポートフォリオのアルファはゼロである。
]<cor-null>

#proof[
  $alpha_F = 0$ を @eq-main-hstar と @eq-main-sr に代入すると $h^* = 0$、$"SR"_"max" = "SR"_M$ となり、上界は $R_M + 0 dot.c G_F = R_M$ で達成される。@thm-main の (ii) より、投資家の保有は $R_M$ と安全資産だけになる。

  後半を示す。CAPM の公理の下では、前巻第 7 章の証券市場線より、すべての資産 $i$ の期待超過収益率は $E[R_i] = beta_i mu_M$ を満たす。長短ポートフォリオ $F$ の重みを $(w_1, ..., w_n)$ とすると、共分散の線形性より
  $ beta_F = "Cov"[sum_(i=1)^n w_i R_i, R_M] / sigma_M^2 = (sum_(i=1)^n w_i "Cov"[R_i, R_M]) / sigma_M^2 = sum_(i=1)^n w_i beta_i $
  であり、期待値の線形性より
  $ E[R_F] = sum_(i=1)^n w_i E[R_i] = sum_(i=1)^n w_i beta_i mu_M = beta_F mu_M $
  である。@lem-orth の第二の主張より
  $ alpha_F = E[R_F] - beta_F mu_M = 0 $
  である。
]

#remark[
  （ロールの批判の先）前巻第 9 章で見たように、すべての資産が $M$ を基準とした証券市場線型の関係を満たすことと、$M$ が平均分散効率的であることは同値である。したがって、一つの長短ポートフォリオについて $alpha_F != 0$ が観測されることは、$M$ が平均分散効率的でないことの観測可能な署名である。ロールの批判は真の市場ポートフォリオの効率性は観測できないため CAPM を検証できないと指摘した。本書はこの批判を読み替える。観測可能な代理インデックスについて測るべき量はアルファであり、アルファの検定は代理インデックス自身の効率性の検定である。効率的なインデックスの周りではどの上乗せも報わず、非効率なインデックスの周りでは上乗せの根拠が残る。投資家が向き合うのは観測できる後者である。
]

== 数値例

#example[
  期待値 $mu_M = 6%$、標準偏差 $sigma_M = 15%$ のインデックスを考える。$"SR"_M = 6\/15 = 0.4$ である。正味の $alpha_F = 1.5%$、$sigma_e = 5%$ の長短ポートフォリオを上乗せする。$"IR"_F = 1.5\/5 = 0.3$ である。

  @cor-alloc の公式を計算する。単位を小数に直すと $mu_M = 0.06$、$sigma_M = 0.15$、$alpha_F = 0.015$、$sigma_e = 0.05$ であり
  $ h^* = (alpha_F sigma_M^2) / (sigma_e^2 mu_M) = (0.015 times 0.0225) / (0.0025 times 0.06) = 0.0003375 / 0.00015 = 2.25 $
  である。すなわち、インデックスの名目 $1$ に対して長短の名目を $2.25$ だけ上乗せする。能動部分の標準偏差は $tau^* = 2.25 times 5% = 11.25%$ であり、これは $("IR"_F\/"SR"_M) sigma_M = 0.3 times 15%\/0.4$ に一致する。能動部分の期待収益率は $2.25 times 1.5% = 3.375%$ である。名目で $2.25$ 倍という上乗せは大きく見えるが、能動リスクの大きさは比 $tau^*\/sigma_M = "IR"_F\/"SR"_M = 0.75$ から読むのが正確である。市場のリスク $15%$ に対して、能動リスクは $11.25%$ である。レバレッジの制約とコスト込みの実装は第 11 章で扱う。

  @cor-limit より、改善後のシャープレシオは
  $ sqrt(0.4^2 + 0.3^2) = sqrt(0.25) = 0.5 $
  であり、改善量は $0.1$ である。近似式の値は $"IR"_F^2\/(2 "SR"_M) = 0.09\/0.8 = 0.1125$ であり、$"IR"_F\/"SR"_M = 0.75$ と小さくないため、近似は真値を少し上回る。

  @cor-horizon より、97.7% の確率で勝つために要する年数は $(2\/0.3)^2 = 44.4$ 年、約 44 年である。一方 @cor-combine により、合成は年月を縮める。残余が互いに無相関な $"IR"_i = 0.2$ のファクターが 4 つあれば $"IR"_"合" = sqrt(4 times 0.2^2) = 0.4$ であり、シャープレシオは $sqrt(0.4^2 + 0.4^2) = 0.566$、必要年数は $(2\/0.4)^2 = 25$ 年まで縮む。残余相関が $rho = -0.5$ の 2 ファクター（各 $"IR" = 0.2$）なら
  $ "IR"_"合"^2 = (2 times 0.2^2) / (1 - 0.5) = 0.16 $
  で $"IR"_"合" = 0.4$ であり、2 因子で 4 因子分に相当する。割安性とモメンタムのように残余が負の相関を持つ組み合わせは合成の算術にとって有利である。歴史上の残余相関がどの程度であるかは第 7 章で調べる。
]<ex-main>

この章で、上乗せの算術は完成した。改良の有無は正味のアルファの符号が定め、上乗せの大きさは @eq-main-hstar の公式が与え、要する年月は @cor-horizon が与える。残るのは入力である。この章では $alpha_F$ と $sigma_e$ を所与の数として扱ったが、それらは観測から推定しなければならない量である。推定の理論を整え（第 2 章）、回帰によってアルファを測る方法を導入し（第 3 章）、CAPM の実証検証のなかでアルファを位置づけ（第 4 章）、ファクターの構築と歴史の証拠を調べ（第 5 章〜第 7 章）、推定値の信用の限界を測り（第 9 章）、プレミアムが残る理由を考え（第 10 章）、コスト込みの実装を設計する（第 11 章）のが、本書の残りの課題である。
