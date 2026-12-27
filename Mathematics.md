# A397903 递归素数和

## 数学证明

称素数 $q$ 合格，当且仅当 $q\notin\{11,13,23\}$。我们证明每个大于 23 的素数都能写成三个两两不同的合格素数之和。记这个性质为 $T(n)$。证明会同时给出每个不小于 69 的奇数都具有 $T(n)$。

### 1. 受限二元和

设 $C(l,u)$ 表示 $[l,u)$ 中每个偶数都能表示成两个互异的合格素数之和。下述两个有限命题足够。

$$
C(32,2097158),\qquad C(4194310,547356678).
$$

复用 [Glazer 的素数表及锚点数据](https://github.com/elliotglazer/ternary-goldbach/tree/bfc85f92f9b4bb369dd488316342444b3da4a666)。设 $W=2^{20}$、$L=1311034$。表的第 $i$ 位若为 1，就表示 $3+2i$ 是素数。表自身由格筛证明，锚点的素性由试除数乘积与一组锚点的乘积互素来证明。将第 4、5、10 位清零得到新表 $S$，从而排除 11、13、23。独立复算核对了原表全部 191349 个标记。

对第一个区间令偶数 $n=6+2j$，故 $13\le j<W$。使用下标至多 299 的 106 个标记 $s$，把每个 $S$ 先右移 $s+1$ 位，再左移 $2s+1$ 位。结果的第 $j$ 位为 1 当且仅当 $2s<j$ 且 $S$ 的第 $j-s$ 位为 1。逐位或所得掩码加上最低 13 位的全 1 掩码，在最低 $W$ 位全部为 1。由此取 $3+2s$ 和 $3+2(j-s)$，第一项严格小于第二项。

第二个区间分成 259 行，起点 $m=4194310+2Wt$，$0\le t<259$。第 $j$ 位代表 $m+2j$。沿用上游证书中除首行以外各行的 18 位下标 $b$ 和四元组偏移 $u\in\{0,105,210,315\}$。设 $v=b+u$，则 $v<262459$。每行检查所有锚点 $m-3-2v$ 为素数，并用修改后的位表重新核验每个 $0\le j<W$ 至少有一个 $v$ 使 $S$ 的第 $j+v$ 位为 1。于是
$$
m+2j=(m-3-2v)+(3+2(j+v)).
$$
前者大于 23 且严格大于后者，后者由表保证合格。仅用 $m\ge4194310$、$j<W$ 和 $v<262459$ 已足够证明严格大小关系。独立复算在实际数据中得到更强的界限，前者至少为 3696103，后者至多为 2621951。

对应源码为 RestrictedGrid.lean、LowWindow.lean、Window0.lean 至 Window3.lean。生成这些源文件时，另用独立整数计算交叉核对，见 Verification/Grid.log。本包已包含所有生成出的 Lean 文件，无需另行生成。Lean 中的证书使用 decide +kernel。证明不信赖 Python 的计算结论。

### 2. 从偶数到中小奇数

若奇素数 $r>23$ 满足 $r+l\le n<r+u$、$n<2r$，且 $C(l,u)$ 成立，奇数 $n$ 就有 $T(n)$。因为 $n-r$ 是所需区间中的偶数，且小于 $r$，所以第三项与余下两项均不同。

在第一个区间依次使用以下 23 个锚点，从 69 覆盖到 9678691 之前。

```
37 41 47 61 89 139 241 449 863 1693 3347 6661 13267 26501 52967 105899
211747 423461 846877 1693711 3387353 5484469 7581533
```

在第二个区间使用以下 10 个锚点继续覆盖，超过 1100000000。

```
5484379 6774433 9354547 14514781 24835243 45476143 86757973 169321631
334448941 664703569
```

每步把下一段起点取为 $\min(2r,r+u)$。Finite397903.lean 核验每个区间起止及锚点素性。剩余素数 29、31、37、41、43、47、53、59、61、67 分别由以下三元组给出。

```
(5,7,17) (5,7,19) (3,5,29) (5,17,19) (7,17,19)
(3,7,37) (7,17,29) (5,17,37) (7,17,37) (17,19,31)
```

设 $H=132000000000000$。对 $1100000000\le n\le H$ 的奇数取 $x=n-4194310$。此时 $10^9\le x\le H$。应用 [SmallGoldbach.OneGap.prime_below](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/OneGap.lean#L159-L204)，得素数
$$
x-46.46\sqrt{x}<r\le x.
$$
由于 $\sqrt{x}\le11490000$，
$$
4194310\le n-r<4194310+46.46\cdot11490000=538019710<547356678<n/2.
$$
故 $r>n/2$，再次应用第二个区间。这里的素数间隙定理使用普通 RH，来源见第 4 节。

### 3. 大奇数

令 $N\ge H$ 是奇数，$L_N=\log N$，$a_N(t)=\Lambda(t)\exp(-t/N)$，记
$$
A_N=\sum_{i+j+k=N}a_N(i)a_N(j)a_N(k),\qquad i,j,k\in\mathbb N.
$$
采用 Glazer 项目中的傅里叶恒等式 [coefficient](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/Coefficient.lean#L15-L28)。[主弧估计](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/SharpFourier.lean) 给出积分实部严格大于 $0.22N^2$，[次弧绝对值估计](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/SharpIntegral.lean) 至多为 $0.43\cdot0.505N^2$。因此
$$
A_N>0.00285N^2.
$$
所用统一估计来自 sharp_wave_error，使用普通 RH 和本原狄利克雷特征的 GRH。Fourier397903.lean 在转化为普通三素数和以前保留下界。

反设没有合格的三元组。将所有表示按下述方法估计，允许重复计入上界。

* 含非素数坐标的贡献。$0\le a_N(t)\le\Lambda(t)$。取一个非素数坐标求和至多为 $\psi(N)-\theta(N)\le2\sqrt N L_N$。另一坐标求和至多为 $\psi(N)\le 2N$，最后坐标已唯一确定且权重至多为 $L_N$。三个位置合计至多为 $12N\sqrt N L_N^2$。这一步改写 Glazer 的 small_nonprime_sharp 的局部证明，不使用其关于不存在任何素数三元组的假设。
* 全部为素数但含有两个相等坐标，或者含有禁值。每个三元组由 $(i,j)$ 唯一确定。三个重复条件各至多 $N+1$ 对，三个禁值各有三个位置，每种也至多 $N+1$ 对。例如 $i=k$ 时为 $(t,N-2t)$，$k=z$ 时为 $(t,N-t-z)$。总贡献至多 $12(N+1)L_N^3$。BadPairs.lean 通过 12 个有限像集的并集给出精确上界。RestrictedCoefficient.lean 把两类估计合并。

[SharpNumerics.lean](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/SharpNumerics.lean) 给出 $L_N^4\le0.098\sqrt N$，且 $L_N\ge32.5$。于是 $12L_N^2\le0.0012\sqrt N$。又 $L_N^3\le L_N^4$ 且 $\sqrt N\ge10000$，所以 $24L_N^3\le0.001N$。归并后
$$
A_N\le12N\sqrt N L_N^2+12(N+1)L_N^3\le0.0022N^2,
$$
与严格下界矛盾。Assembly.lean 负责数值比较和三段拼接。

### 4. 解析输入和递归定义

[GoldbachOpenAI.lean](https://github.com/elliotglazer/ternary-goldbach/blob/bfc85f92f9b4bb369dd488316342444b3da4a666/GoldbachOpenAI.lean) 用 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis 和 OAI.NumberTheory.GRH.generalized_riemann_hypothesis 导出普通 RH 和本原特征在整个开临界带内的 GRH。后者从结论中剔除的平凡零点实部非正。这里使用仓库内完整的形式定理接口，不以有限高度验算推出一般零点结论。Conditional397903.lean 保持两个显式前提，Result.lean 用上述两个库声明消除它们。复编和公理核查记录见 Verification 目录。

对合格素数强归纳。小于等于 23 的合格素数为 2、3、5、7、17、19。前两个是构造子，其余由 $5=2+3$、$7=2+5$、$17=2+3+5+7$、$19=2+17$ 得到。对于更大者，前述三元组的三个素数均更小，因而都是递归素数。由原题的 ofSum 构造子得到该素数也是递归素数。再对任意原题指定的 $p$ 使用同一三元组，取三元素集合，直接得到题面的析取结论。17 的四项只在递归内部使用。Recovery.lean 不依赖完整 R1 归约，也不预设待证命题。

