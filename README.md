# 二项欧拉多项式的相邻交错

**结论**：对所有 n ≥ 0，二项欧拉多项式 Ã_n 的根与 Ã_{n+1} 的根交错。

**更正（2026-12-02）**：这**不是新结果**。本仓库发布时误以为该问题尚未解决；实际上它已于 2026-10-13 在
P. Alexandersson 的 RealRooted 仓库中被证明并用 Lean 形式化
（[PR #1685](https://github.com/PerAlexandersson/RealRooted/pull/1685)，
定理 `HaglundZhang.binomialEulerianPolynomial_strictInterl_succ`），而且那里证明的是更强的严格交错。
本仓库只是一份较晚的、方法不同的独立证明，优先权属于上述工作。

**状态**：这份证明由 AI（Claude）辅助完成，**尚未经过同行评审**。每一步都用有理数精确计算做过核验，
另请了一个独立的 AI 审稿过程逐条复查，但这都不能代替数学家的审阅。欢迎指出错误。

## 问题

对排列 σ ∈ S_n，记 exc 为超越数（σ(i) > i 的个数），fix 为不动点个数。二项欧拉多项式为

    Ã_n(t) = Σ_{σ ∈ S_n} (1+t)^{fix(σ)} t^{exc(σ)}

例如 Ã_2 = 1+3t+t²，Ã_3 = 1+7t+7t²+t³。Haglund 与 Zhang（2019）证明了 Ã_n 只有实根；
“Ã_n 与 Ã_{n+1} 的根是否交错”在 P. Alexandersson 的
[实根多项式公开问题页](https://www.symmetricfunctions.com/realRootedOpenProblems.htm)
上仍列为未解决（2026-11-30 查阅），但如上方更正所述，当时它已在 RealRooted 仓库中被证明。

## 证明思路

完整证明见 [proof.md](proof.md)（英文）。主线如下：

1. **三变量加细**。令 H_n(α,β,γ) = Σ_σ α^{exc} β^{aexc} γ^{fix}，则 Ã_n(t) = H_n(t,1,1+t)。
   把 n+1 插入环的标准论证给出 H_{n+1} = γH_n + αβ(∂_α+∂_β+∂_γ)H_n。
2. **平移变量**。沿直线 (α,β,γ) = (a+s, b+s, a+b+s) 看，上式变成关于 s 的一阶方程。
   设 G_n(s) = Σ_k c_{n,k}(a,b) s^k，则系数满足
   c_{n+1,k} = (k+1)[ab·c_{n,k+1} + (a+b)·c_{n,k}] + k·c_{n,k−1}，系数全部非负。
3. **Borel 型变换**。令 P_n(a,b;w) = Σ_k c_{n,k} w^k/k!，则 P_{n+1} = T P_n，其中
   T = (1+a∂)∘w∘(1+b∂) + b（∂ 是对 w 求导）。
4. **两个初等引理**。若 a,b ≥ 0 且 f 的根全 ≤ 0，或 ab < 0 且 f 只有实根，则 Tf 只有实根。
   两者都只用中值定理式的变号计数。由此对一切实数 a,b，P_n 关于 w 只有实根。
5. **稳定性**。由 Gårding 的双曲多项式定理，齐次多项式 P_n(a,b;w) 是稳定多项式，
   于是 S_n := c_{n,1}(t,1) 与 Ã_n = c_{n,0}(t,1) 交错。
6. **收尾**。Ã_{n+1} = (1+t)Ã_n + t·S_n，两项都被 Ã_n 交错，故和也被 Ã_n 交错。

没有证明的部分：严格交错（根互不相同）。这一点只对 n ≤ 60 做了精确计算验证
（严格交错已由上面提到的 RealRooted PR #1685 证明）。

## 验证脚本

只依赖 Python 3 标准库，全部用整数或有理数精确运算。

```bash
python3 scripts/verify_interlacing.py 60
```

对所有 n ≤ 60 精确验证 Ã_n 的根为负实单根且被 Ã_{n−1} 的根严格交错（约半分钟）。

```bash
python3 scripts/verify_proof.py
```

逐步核验证明中的恒等式与引理：递推与定义的一致性、引理 A 和 B（各数千个随机实例，Sturm 序列判定）、
P_n 对随机实数 a,b 的实根性，以及最终的交错结论。

## 文件

- [proof.md](proof.md)：完整证明
- [scripts/verify_interlacing.py](scripts/verify_interlacing.py)：n ≤ 60 的精确验证
- [scripts/verify_proof.py](scripts/verify_proof.py)：证明各步骤的精确核验
