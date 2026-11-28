#import "../setup.typ": definition, axiom, theorem, lemma, corollary, example, remark, proof, eqref, term-meta
#import "@preview/cetz:0.5.2"

= 回帰分析

前章では一つの期待値を推定する枠組みを整えた。資産価格の実証で必要になるのは、一つの期待値と、市場との連動の強さの同時の推定である。資産の収益率は市場の収益率とともに動く。この連動を直線で近似し、直線の切片と傾きを観測から推定する方法が回帰分析である。この章では前巻第 2 章の二次関数の最小化を用いて最小二乗法を導き、市場モデルの切片としてアルファを測る手続きを定式化する。この章の定理の証明は付録Bに置く。

== 最小二乗法

観測の組 $(x_1, y_1), ..., (x_T, y_T)$ が与えられたとする。$y_t$ 側を、この章で推定の対象となる量の観測として#term-meta((kana: "ひせつめいりょうすう", ja: "被説明変数", en: "response variable"))#strong[被説明変数]（response variable）、$x_t$ 側を、$y_t$ の動きを説明するために使う観測として#term-meta((kana: "せつめいりょうすう", ja: "説明変数", en: "explanatory variable"))#strong[説明変数]（explanatory variable）と呼ぶ。$y_t$ を $x_t$ の一次関数 $a + b x_t$ で近似することを考える。近似の良さを、各観測と直線の差
$ hat(u)_t = y_t - a - b x_t $
で測る。$hat(u)_t$ を#term-meta((kana: "ざんさ", ja: "残差", en: "residual"))#strong[残差]（residual）と呼ぶ。

#definition[
  実数の組 $(a, b)$ の関数
  $ "SSR"(a, b) = sum_(t=1)^T hat(u)_t^2 = sum_(t=1)^T (y_t - a - b x_t)^2 $
  を考え、$"SSR"$ を最小にする実数の組 $(hat(a), hat(b))$ を求める方法を#term-meta((kana: "さいしょうじじょうほう", ja: "最小二乗法", en: "ordinary least squares"))#strong[最小二乗法]（ordinary least squares、OLS）と呼ぶ。ただし $x_1, ..., x_T$ がすべて等しくない、すなわち
  $ sum_(t=1)^T (x_t - overline(x))^2 > 0 $
  を仮定する。ここで $overline(x)$ と $overline(y)$ は $x_t$、$y_t$ の標本平均である。
]<def-ols>

#theorem[
  （最小二乗推定量）最小二乗法の解は次の公式で与えられ、存在して一意である。
  $ hat(b) = (sum_(t=1)^T (x_t - overline(x))(y_t - overline(y))) / (sum_(t=1)^T (x_t - overline(x))^2), quad hat(a) = overline(y) - hat(b) overline(x) $ <eq-ols-formula>
]<thm-ols-formula>

#definition[
  $x$ と $y$ の#term-meta((kana: "ひょうほんきょうぶんさん", ja: "標本共分散", en: "sample covariance"))#strong[標本共分散]（sample covariance）を
  $ S_(x y) = 1/(T - 1) sum_(t=1)^T (x_t - overline(x))(y_t - overline(y)) $
  と定める。$y = x$ とすれば @def-svar の標本分散 $S_x^2$ に一致する。
]<def-scov>

@eq-ols-formula の傾きは $S_(x y)$ と $S_x^2$ の比
$ hat(b) = S_(x y) / S_x^2 $
と書き直せる。分子分母の $1\/(T - 1)$ が約分できるからである。前巻第 7 章と第 8 章で母集団の量として定義したベータが共分散と分散の比であったことと、まったく同じ形をしている。最小二乗法の傾きは母集団のベータの標本版である。この対応を母集団の側で正当化するのがこの章の中心的な観察である。

#lemma[
  （残差の直交性）最小二乗推定量 $(hat(a), hat(b))$ に対する残差 $hat(u)_t = y_t - hat(a) - hat(b) x_t$ は
  $ sum_(t=1)^T hat(u)_t = 0, quad sum_(t=1)^T x_t hat(u)_t = 0 $
  を満たす。すなわち残差は定数成分と説明変数の成分のどちらとも直交している。
]<lem-orth-resid>

この直交性が回帰を射影として読む視点を与える。最小二乗法は $y$ の観測ベクトルから $1$ と $x$ で張れる成分をできるだけ取り除き、残りを残差として残す操作である。取り除けた分の大きさを測るのが次の分解である。

@fig-resid は観測点の散布に最小二乗直線を重ね、各観測点から直線までの縦の線分として残差 $hat(u)_t$ を表したものである。@eq-ols-formula の $hat(a) = overline(y) - hat(b) overline(x)$ により、直線は標本平均の点 $(overline(x), overline(y))$ を通る。

#figure(
  cetz.canvas(length: 0.3cm, {
    import cetz.draw: *
    let pts = ((2, 3.1), (4, 2.4), (6, 4.7), (8, 4.5), (10, 6.8), (12, 6.4), (14, 8.7), (16, 7.9), (18, 10.0), (20, 9.8), (22, 12.0), (24, 11.9))
    let n = pts.len()
    let sx = 0
    let sy = 0
    for p in pts {
      sx = sx + p.at(0)
      sy = sy + p.at(1)
    }
    let xb = sx / n
    let yb = sy / n
    let sxy = 0
    let sxx = 0
    for p in pts {
      sxy = sxy + (p.at(0) - xb) * (p.at(1) - yb)
      sxx = sxx + (p.at(0) - xb) * (p.at(0) - xb)
    }
    let b = sxy / sxx
    let a = yb - b * xb
    let fit(x) = a + b * x
    line((0, 0), (28, 0), stroke: 0.7pt + black)
    line((0, 0), (0, 14.5), stroke: 0.7pt + black)
    content((28, -0.7), [$x_t$], anchor: "north-east")
    content((0, 14.9), [$y_t$], anchor: "south")
    line((1, fit(1)), (26, fit(26)), stroke: 0.9pt + black)
    for p in pts {
      line((p.at(0), p.at(1)), (p.at(0), fit(p.at(0))), stroke: 0.4pt + gray)
    }
    for p in pts {
      circle(p, radius: 0.22, fill: black)
    }
    circle((xb, yb), radius: 0.22, fill: white, stroke: 0.9pt + black)
    content((9.5, 12.8), [最小二乗直線], anchor: "south")
    line((9.5, 12.6), (9.5, fit(9.5) + 0.3), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((4.5, 1.4), [残差 $hat(u)_t$], anchor: "north-west")
    line((5.8, 1.6), (5.95, 4.15), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((25, 5.8), [観測点], anchor: "west")
    line((24.8, 6.05), (20.2, 9.55), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
    content((15.5, 3.2), [$(overline(x), overline(y))$], anchor: "north-east")
    line((15.3, 3.4), (13.15, 7.15), stroke: 0.5pt + black, mark: (end: (symbol: ">", scale: 0.7)))
  }),
  caption: [最小二乗直線と各観測点の残差],
  supplement: [図],
)<fig-resid>


#theorem[
  （二乗和の分解）全変動、回帰で説明された変動、残差の変動を
  $ "TSS" = sum_(t=1)^T (y_t - overline(y))^2, quad "ESS" = sum_(t=1)^T (hat(y)_t - overline(y))^2, quad "SSR" = sum_(t=1)^T hat(u)_t^2 $
  と書くと、$hat(y)_t = hat(a) + hat(b) x_t$ に対して
  $ "TSS" = "ESS" + "SSR" $
  が成り立つ。
]<thm-decomp>

#definition[
  @thm-decomp の分解における回帰で説明された変動の割合
  $ R^2 = "ESS" / "TSS" = 1 - "SSR" / "TSS" $
  を#term-meta((kana: "けっていけいすう", ja: "決定係数", en: "coefficient of determination"))#strong[決定係数]（coefficient of determination）と呼ぶ。二乗和の分解より $0 <= R^2 <= 1$ が成り立つ。
]<def-r2>

$R^2$ は被説明変数の変動のうち直線の傾きで説明できる割合である。市場の収益率を説明変数とする資産の回帰では、$R^2$ が大きい資産は固有の動きが小さいことを意味する。前巻第 10 章で見た分散共分散のファクター分解 $bold(Sigma) = bold(B) bold(Sigma)_F bold(B)^T + bold(Sigma)_epsilon$ は、ここでの変動の分解の母集団版と読める。回帰はその分解を観測から推定する手続きである。

== 市場モデルとアルファ・ベータの推定

前節の最小二乗法は観測値への直線の当てはめであった。統計的な推定として使うには観測が確率変数の実現値であるという模型を置く。母集団の側でアルファとベータを定義し、市場モデルとして整えるのがこの節の課題である。

#lemma[
  （母回帰の直交分解）$E[R_i]$、$E[R_M]$、$V[R_M] > 0$ が存在するとき、
  $ beta_i = "Cov"[R_i, R_M] / V[R_M], quad alpha_i = E[R_i] - beta_i E[R_M], quad e = R_i - alpha_i - beta_i R_M $
  と定めると、$E[e] = 0$ と $"Cov"[e, R_M] = 0$ が成り立つ。
]<lem-pop-decomp>

#proof[
  共分散の線形性（前巻第 3 章）より
  $ "Cov"[e, R_M] = "Cov"[R_i - beta_i R_M, R_M] = "Cov"[R_i, R_M] - beta_i V[R_M] = "Cov"[R_i, R_M] - "Cov"[R_i, R_M] = 0 $
  である。期待値の線形性と $alpha_i$ の定義より
  $ E[e] = E[R_i] - alpha_i - beta_i E[R_M] = E[R_i] - (E[R_i] - beta_i E[R_M]) - beta_i E[R_M] = 0 $
  である。
]

#definition[
  （市場モデル）資産 $i$ の超過収益率 $R_(i t)$ が、市場の超過収益率 $R_(M t)$ と、市場と無相関な#term-meta((kana: "ごさこう", ja: "誤差項", en: "error term"))#strong[誤差項]（error term）$e_t$ を通じて
  $ R_(i t) = alpha_i + beta_i R_(M t) + e_t $
  と書けるとき、この模型を資産 $i$ の#term-meta((kana: "しじょうもでる", ja: "市場モデル", en: "market model"))#strong[市場モデル]（market model）と呼ぶ。$alpha_i$ と $beta_i$ は @lem-pop-decomp による量とし、$alpha_i$ を資産 $i$ の#term-meta((kana: "あるふぁ", ja: "アルファ", en: "alpha"))#strong[アルファ]（alpha）、$beta_i$ を資産 $i$ の#term-meta((kana: "べーた", ja: "ベータ", en: "beta"))#strong[ベータ]（beta）と呼ぶ。
]<def-market-model>

母回帰の直交分解は任意の収益率に対して $alpha_i$、$beta_i$、$e$ を定義する恒等的な操作であり、成立するかどうかの仮定を含まない。市場モデルで付加する仮定は、誤差項の観測 $e_1, ..., e_T$ が互いに独立で、共通の期待値 $0$ と共通の分散 $sigma_e^2 > 0$ を持つことである。推論はこの条件の下で行う。

この定義と第 8 章の定義の関係を確かめておく。@def-alpha は長短ポートフォリオ $F$ に対して同じ式で $beta_F$ と $alpha_F$ を定めた。すなわち第 8 章のアルファとベータは長短ポートフォリオを市場モデルに置いたときのアルファとベータである。前巻第 7 章で証明したベータの分解は母回帰の直交分解を連動成分 $beta_i R_M$ と無相関な成分 $e$ への分割として読める。本書を通して、アルファとベータはこの一つの定義を指す。

観測 $(R_(M t), R_(i t))$ に対して @def-ols の最小二乗法を適用すると、$hat(a) = hat(alpha)_i$、$hat(b) = hat(beta)_i$ が $alpha_i$、$beta_i$ の推定量である。推定量の精度は次の定理が与える。

#theorem[
  （回帰推定量の標準誤差）$x_1, ..., x_T$ を固定された数、$y_t = a + b x_t + e_t$ を誤差項の観測が互いに独立で共通の期待値 $0$ と共通の分散 $sigma_e^2 > 0$ を持つ模型とする。このとき最小二乗推定量 $hat(b)$、$hat(a)$ は不偏推定量であり、その分散は
  $ V[hat(b)] = sigma_e^2 / (sum_(t=1)^T (x_t - overline(x))^2), quad V[hat(a)] = sigma_e^2 (1/T + overline(x)^2 / (sum_(t=1)^T (x_t - overline(x))^2)) $
  である。さらに残差の2乗和を $sum hat(u)_t^2$ とすると、
  $ hat(sigma)_e^2 = 1/(T - 2) sum_(t=1)^T hat(u)_t^2 $
  は $sigma_e^2$ の不偏推定量である。
]<thm-se>

$hat(sigma)_e$ を $hat(b)$、$hat(a)$ の分散の式に代入した平方根が、標準誤差の推定値である。@def-tstat に従えば、アルファがゼロかどうかの検定は
$ t = hat(alpha)_i / "SE"[hat(alpha)_i] $
の絶対値を $2$ と比べることで行える。前巻第 6 章のシャープレシオの推定と同じ形式がここにも現れていることに注意する。

#remark[
  （t 統計量と情報比率）説明変数を市場とするとき、回帰の傾きが $beta = 0$ の資産のアルファの t 統計量を近似的に評価できる。この資産は市場と無相関であるから $alpha = E[R_i]$ であり、$hat(alpha)$ の標準誤差は $hat(sigma)_e\/sqrt(T)$ で近似される。$hat(sigma)_e$ は資産の標準偏差 $hat(sigma)_i$ にほぼ等しいから
  $ t tilde.op (hat(alpha) / hat(sigma)_i) sqrt(T) = hat("IR") sqrt(T) $
  である。ここで $hat("IR")$ は情報比率の標本版である。右辺は第 8 章の系（期間）が与える勝率 $Phi("IR" sqrt(T))$ の引数の標本版であり、@cor-sr-t と同じ形である。アルファの統計的な確からしさと、上乗せが長期で報われる確率は、同じ $sqrt(T)$ 則に従う。
]

== 多重回帰

CAPM の検証やファクターの評価では、市場だけでなく複数の説明変数を使う回帰が必要になる。モデルを
$ y_t = a + b_1 x_(1 t) + ... + b_K x_(K t) + u_t quad (t = 1, ..., T) $
と書き、残差の2乗和を最小にする係数の組 $(hat(a), hat(b)_1, ..., hat(b)_K)$ を求める方法を#term-meta((kana: "じゅうかいき", ja: "重回帰", en: "multiple regression"))#strong[重回帰]（multiple regression）と呼ぶ。最小二乗法の多変数版である。解は $K + 1$ 本の一次方程式系の解として表され、その解の公式は行列形式で書けるが、本書では重回帰の解の存在と標準誤差の公式を統計学の標準的な結果として用いる @johnson2013。

重回帰の役割は複数の説明変数の下でアルファを測ることである。市場と $K$ 個のファクターを説明変数とし、資産 $i$ の超過収益率を
$ R_(i t) = alpha_i + b_1 R_(M t) + sum_(k=2)^(K+1) b_k F_(k t) + e_t $
と回帰したとき、$alpha_i$ は市場とこれらのファクターすべてで説明されない平均の成分を表す。単一の説明変数のときの $alpha_i$ が市場で説明されない成分であったのに対し、重回帰の $alpha_i$ はファクターを加えるほど小さい自由度しか残さない。CAPM の検証は説明変数を市場のみとし、すべての資産で $alpha_i = 0$ が成り立つかを調べる。ファクターを追加した模型でなお $alpha_i != 0$ の資産が残るとき、追加したファクターでも説明できない平均の成分がある。

複数の資産について $alpha_i$ が同時にゼロかどうかを検定する枠組みとして、GRS 検定が標準的に使われる。GRS 検定は重回帰の各切片が同時にゼロであるという帰無仮説の下で特定の統計量が F 分布に従うことを利用する。この統計量の構成と分布は標準的な結果であり、本書では結果のみを用いる @gibbons1989。この検定の意味を読む準備は次章で整える。
