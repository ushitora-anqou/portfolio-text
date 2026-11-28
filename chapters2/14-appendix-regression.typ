#import "../setup.typ": definition, axiom, theorem, lemma, corollary, example, remark, proof, eqref, appendix-count, term-meta

#appendix-count.update(2)

#heading(numbering: none)[付録B　第3章の補題と定理の証明]

この付録では、第 3 章で述べた定理と補題の主張を再掲し、その証明を章の順に与える。使う道具は前巻第 2 章の二次関数の最小化、前巻第 3 章の期待値と分散の性質、および付録Aの結果だけである。

#heading(level: 2, numbering: none)[B.1　最小二乗推定量の公式]

@thm-ols-formula（最小二乗推定量）。最小二乗法の解は
$ hat(b) = (sum_(t=1)^T (x_t - overline(x))(y_t - overline(y))) / (sum_(t=1)^T (x_t - overline(x))^2), quad hat(a) = overline(y) - hat(b) overline(x) $
で与えられ、存在して一意である。
#proof[
  第一段階として、$b$ を固定したときの $a$ についての最小化を行う。$z_t = y_t - b x_t$ とおくと $"SSR"(a, b) = sum_(t=1)^T (z_t - a)^2$ である。$z$ の標本平均を $overline(z) = overline(y) - b overline(x)$ と書くと、
  $ sum_(t=1)^T (z_t - a)^2 = sum_(t=1)^T [(z_t - overline(z)) + (overline(z) - a)]^2 = sum_(t=1)^T (z_t - overline(z))^2 + T (overline(z) - a)^2 $
  である。中央の2倍の項は $sum_(t=1)^T (z_t - overline(z)) = 0$ により消えた。第二項は $a = overline(z) = overline(y) - b overline(x)$ のときに限って $0$ となり、これは $a$ についての最小点である。第一項は $a$ に依らない。したがって任意の $b$ に対し、$a$ の最適な選び方は
  $ a(b) = overline(y) - b overline(x) $
  であり、残された問題は $b$ についての一変数の最小化
  $ "SSR"(b) = min_a "SSR"(a, b) = sum_(t=1)^T [(y_t - overline(y)) - b (x_t - overline(x))]^2 $
  である。

  第二段階として、$v_t = y_t - overline(y)$、$w_t = x_t - overline(x)$ とおいて展開すると
  $ "SSR"(b) = sum_(t=1)^T (v_t - b w_t)^2 = sum_(t=1)^T v_t^2 - 2 b sum_(t=1)^T v_t w_t + b^2 sum_(t=1)^T w_t^2 $
  である。右辺は $b$ の二次関数であり、$sum w_t^2 > 0$ であるから下に凸である。前巻第 2 章の二次関数の最小化により、最小点は
  $ b^* = (sum_(t=1)^T v_t w_t) / (sum_(t=1)^T w_t^2) = (sum_(t=1)^T (x_t - overline(x))(y_t - overline(y))) / (sum_(t=1)^T (x_t - overline(x))^2) $
  であり、この点で最小値 $sum v_t^2 - (sum v_t w_t)^2 / sum w_t^2$ を取る。二次関数の最小点は一意であるから、$(hat(a), hat(b)) = (overline(y) - b^* overline(x), b^*)$ が最小二乗法の解であり、主張の公式に一致する。
]

#heading(level: 2, numbering: none)[B.2　残差の直交性]

@lem-orth-resid（残差の直交性）。最小二乗推定量に対する残差は
$ sum_(t=1)^T hat(u)_t = 0, quad sum_(t=1)^T x_t hat(u)_t = 0 $
を満たす。
#proof[
  記号を B.1 と同じく $v_t = y_t - overline(y)$、$w_t = x_t - overline(x)$ とし、$hat(b) = sum v w \/ sum w^2$ と書く。残差は
  $ hat(u)_t = y_t - hat(a) - hat(b) x_t = (y_t - overline(y)) - hat(b) (x_t - overline(x)) = v_t - hat(b) w_t $
  である。ここで $hat(a) = overline(y) - hat(b) overline(x)$ を用いた。この表示から
  $ sum_(t=1)^T hat(u)_t = sum_(t=1)^T v_t - hat(b) sum_(t=1)^T w_t = 0 - hat(b) dot.c 0 = 0 $
  である。次に
  $ sum_(t=1)^T w_t hat(u)_t = sum_(t=1)^T v_t w_t - hat(b) sum_(t=1)^T w_t^2 = sum_(t=1)^T v_t w_t - (sum_(t=1)^T v_t w_t / sum_(t=1)^T w_t^2) sum_(t=1)^T w_t^2 = 0 $
  である。最後に $x_t = overline(x) + w_t$ なので
  $ sum_(t=1)^T x_t hat(u)_t = overline(x) sum_(t=1)^T hat(u)_t + sum_(t=1)^T w_t hat(u)_t = 0 $
  を得る。
]

#heading(level: 2, numbering: none)[B.3　二乗和の分解]

@thm-decomp（二乗和の分解）。$hat(y)_t = hat(a) + hat(b) x_t$ に対して
$ "TSS" = "ESS" + "SSR" $
が成り立つ。
#proof[
  B.2 と同じ記号で、各観測の偏差を
  $ y_t - overline(y) = (hat(y)_t - overline(y)) + hat(u)_t $
  と分ける。$hat(y)_t - overline(y) = hat(b) w_t$、$hat(u)_t = v_t - hat(b) w_t$ であるから、この等式は成立する。両辺の2乗を $t$ について足すと
  $ sum_(t=1)^T (y_t - overline(y))^2 = sum_(t=1)^T (hat(y)_t - overline(y))^2 + 2 sum_(t=1)^T (hat(y)_t - overline(y)) hat(u)_t + sum_(t=1)^T hat(u)_t^2 $
  である。中央の項は
  $ sum_(t=1)^T (hat(y)_t - overline(y)) hat(u)_t = hat(b) sum_(t=1)^T w_t hat(u)_t = 0 $
  であり、B.2 の結果により消える。残った二項が "ESS" と "SSR" そのものであるから、主張が成り立つ。さらに B.1 の最小値の式より $"SSR" >= 0$ であり、$"ESS" = hat(b)^2 sum w^2 = (sum v w)^2 / sum w^2 >= 0$ であるから、@def-r2 の決定係数は $0 <= R^2 <= 1$ を満たす。
]

#heading(level: 2, numbering: none)[B.4　回帰推定量の標準誤差]

@thm-se（回帰推定量の標準誤差）。$x_1, ..., x_T$ を固定された数、$y_t = a + b x_t + e_t$ を、誤差項の観測が互いに独立で共通の期待値 $0$ と共通の分散 $sigma_e^2 > 0$ を持つ模型とする。このとき
$ V[hat(b)] = sigma_e^2 / (sum_(t=1)^T (x_t - overline(x))^2), quad V[hat(a)] = sigma_e^2 (1/T + overline(x)^2 / (sum_(t=1)^T (x_t - overline(x))^2)) $
であり、さらに
$ E[1/(T - 2) sum_(t=1)^T hat(u)_t^2] = sigma_e^2 $
が成り立つ。特に $hat(b)$、$hat(a)$ は不偏推定量である。
#proof[
  以下 $w_t = x_t - overline(x)$、$W = sum_(t=1)^T w_t^2 > 0$、$v_t = y_t - overline(y)$ と書く。

  第一に、$hat(b)$ を誤差項で表す。@eq-ols-formula の分子は $sum w_t y_t = sum w_t (a + b x_t + e_t)$ と展開できる。$sum w_t = 0$ であり、$x_t = overline(x) + w_t$ より $sum w_t x_t = overline(x) sum w_t + W = W$ であるから
  $ sum_(t=1)^T w_t y_t = b W + sum_(t=1)^T w_t e_t $
  であり、両辺を $W$ で割って
  $ hat(b) = b + sum_(t=1)^T lambda_t e_t, quad lambda_t = w_t / W $
  を得る。ここで $sum lambda_t = 0$、$sum lambda_t x_t = 1$、$sum lambda_t^2 = 1\/W$ が成り立つ。最後の等式は $sum lambda_t^2 = sum w_t^2 / W^2 = W\/W^2$ による。

  第二に、$hat(b)$ の期待値と分散を計算する。$E[e_t] = 0$ より $E[hat(b)] = b$ であり、不偏性が成り立つ。分散は $e_t$ が互いに独立であることから前巻第 3 章の分散の加法性により
  $ V[hat(b)] = V[sum_(t=1)^T lambda_t e_t] = sum_(t=1)^T lambda_t^2 V[e_t] = (1/W) sigma_e^2 $
  である。

  第三に、$hat(a)$ を誤差項で表す。$hat(a) = overline(y) - hat(b) overline(x) = sum_(t=1)^T (1\/T - overline(x) lambda_t) y_t$ である。係数を $c_t = 1\/T - overline(x) lambda_t$ とおくと、$sum c_t = 1 - overline(x) sum lambda_t = 1$ であり、$sum c_t x_t = overline(x) - overline(x) dot.c 1 = 0$ である。したがって
  $ hat(a) = sum_(t=1)^T c_t (a + b x_t + e_t) = a + sum_(t=1)^T c_t e_t $
  であり、$E[hat(a)] = a$、および同様に
  $ V[hat(a)] = sigma_e^2 sum_(t=1)^T c_t^2 = sigma_e^2 (1/T + overline(x)^2 / W) $
  である。$sum c_t^2$ の計算では $sum c_t^2 = sum (1\/T)^2 - 2(1\/T) overline(x) sum lambda_t + overline(x)^2 sum lambda_t^2 = 1\/T + overline(x)^2\/W$ を用いた。

  第四に、残差の2乗和の期待値を計算する。B.2 と同じ表示 $hat(u)_t = v_t - hat(b) w_t$ の出発点に立つ。$y_t - overline(y) = b w_t + (e_t - overline(e))$ であるから
  $ hat(u)_t = (e_t - overline(e)) - (hat(b) - b) w_t $
  である。2乗して足すと
  $ sum_(t=1)^T hat(u)_t^2 = sum_(t=1)^T (e_t - overline(e))^2 - 2 (hat(b) - b) sum_(t=1)^T w_t (e_t - overline(e)) + (hat(b) - b)^2 W $
  である。中央の和は $overline(e) sum w_t = 0$ より $sum w_t (e_t - overline(e)) = sum w_t e_t = (hat(b) - b) W$ であるから
  $ sum_(t=1)^T hat(u)_t^2 = sum_(t=1)^T (e_t - overline(e))^2 - (hat(b) - b)^2 W $
  が成り立つ。

  第一項の期待値は付録Aと同じ計算による。$E[e_t] = 0$ なので
  $ E[sum_(t=1)^T (e_t - overline(e))^2] = E[sum_(t=1)^T e_t^2] - T E[overline(e)^2] $
  であり、$E[e_t^2] = sigma_e^2$、$V[overline(e)] = sigma_e^2\/T$（付録Aの結果）より
  $ E[sum_(t=1)^T (e_t - overline(e))^2] = T sigma_e^2 - T dot.c sigma_e^2 / T = (T - 1) sigma_e^2 $
  である。第二項の期待値は第二の計算より $E[(hat(b) - b)^2] W = V[hat(b)] W = sigma_e^2$ である。したがって
  $ E[sum_(t=1)^T hat(u)_t^2] = (T - 1) sigma_e^2 - sigma_e^2 = (T - 2) sigma_e^2 $
  であり、両辺を $T - 2$ で割って主張を得る。

  標本分散の分母が $n - 1$ であったのと同じ論理で、回帰の分母が $T - 2$ であることに注意する。残差は $sum hat(u)_t = 0$ と $sum w_t hat(u)_t = 0$ の二つの拘束を満たすため、2乗和の期待値が $T sigma_e^2$ からさらに $sigma_e^2$ ずつ減る。拘束の個数をちょうど差し引いたのが $T - 2$ である。
]
