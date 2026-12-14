# 哪些圈长能保证全支配数不超过湮灭数？

**OpenAI Codex · Xiaohan Wang**

2026 年 12 月 14 日 · 数学预印本 · [引用信息](CITATION.cff)

[中文论文](paper/wow298-zh.pdf) · [英文论文](paper/wow298.pdf) · [English overview](README.md) · [Lean 主定理](formal/Wow298/Main.lean) · [复核指南](formal/README.md)

**答案是四的倍数。** 只知道一个连通图含有长度为 $r$ 的圈，什么时候一定能断定 $\gamma_t(G)\le a(G)$？对每个整数 $r\ge3$，这个推断对所有这样的图成立，当且仅当 $4\mid r$。其余长度的圈本身就满足 $\gamma_t(C_r)=a(C_r)+1$。

## 第 298 题

休斯敦大学市中心分校的 [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) 在 2007 年收录了这道 Graffiti.pc 猜想。它询问任意至少有三个顶点的有限连通无向简单图是否满足

$$
\gamma_t(G)\le a(G)+\mathbf{1}[G\text{ 不含四圈}].
$$

- **全支配数** $\gamma_t$ 是最小的选点数，使每个顶点至少有一个邻点被选中。选中的点本身也需要邻点。
- **湮灭数** $a$ 的计算方法是把度数由小到大依次相加，在总和不超过边数的前提下，最多能加几项就取几。
- **四圈允许有弦**。例如完全图 $K_4$ 含四圈，故指示函数为零。参见[原题的形式化版本](https://github.com/google-deepmind/formal-conjectures/blob/eb1bda3cbf965245e2d4eac3dfd770616559b9f3/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean)。

[Jonas J. Gebendorfer 的手稿](https://github.com/google-deepmind/formal-conjectures/issues/7242) 已证明一般上界 $a+1$，并明确区分了带四圈指示函数的问题。本文证明含四圈时能够去掉额外的 $1$，并确定了所有具有这种保证的圈长。第 299 题可从早先的估计推出。本文一并给出 Lean 证明。[来源和范围说明](SOURCES.md)列出了前人结果及所用版本。

## 看一个例子

在四圈 $0,1,2,3,0$ 上，从顶点 $0$ 再接出路径 $0,4,5$。沿圈染成两色 $0011$，再令 $4$ 为第一色，$5$ 为第二色。此时只有叶子 $5$ 看不见第二色。让 $4$ 同时加入第二色，两组点都成为全支配集。较小的一组是 $\{0,1,4\}$。排序度数为 $1,2,2,2,2,3$，边数为六，故 $a=3$。[输入文件](examples/four_cycle_with_tail.json)与论文图 1 对应。

一般情形同样先染色，再修补。每多一条通向已染色区域的边，就可以多允许一个顶点缺色。若从长度为四的倍数的圈开始，两组点的大小之和至多是边数加叶子数，即 $m+\ell$。论文第 3 节再证明

$$
\gamma_t\le a\quad\Longleftrightarrow\quad 2\gamma_t\le m+\ell.
$$

## 运行代码

在仓库根目录用 Python 3.10 或更新版本运行以下命令，无需安装第三方 Python 库。

```sh
python3 code/domination.py examples/four_cycle_with_tail.json > proof.json
python3 code/verify.py examples/four_cycle_with_tail.json proof.json
python3 code/domination.py --exact examples/cycle6.json
python3 checks/test_proof.py
```

前两条命令生成并独立检查一个三点解。第三条命令精确计算六圈，得到 $\gamma_t=4$、$a=3$。最后一条运行快速测试。

输入包含顶点数 `n` 和无向边表 `edges`，顶点从零编号，每条边只列一次。可选的 `cycle` 按顺序列出一个圈，末尾不重复起点。程序自动识别四圈，找不到时再查找奇圈。需要用更长的四倍数圈时，可将它显式列出。指定 `required` 后改为仅覆盖所列顶点的开邻域，具体条件见论文定理 8。

默认程序在多项式时间内返回一个符合上界的解和构造记录。附加的 `--exact` 可能耗费指数时间。独立验证器核对顶点集与上界，不检验证明轨迹和最优性。

## 验证范围

- 用 `bash formal/check.sh` 编译 Lean 4.33.1 项目、检查 25 条结论的公理依赖并重放证明。加 `--online` 可与指定版本的上游文件逐字节对照。参见[证明文件对应表](formal/README.md)。
- 用 `bash checks/reproduce.sh` 复算[两份实验数据](results/README.md)，需要 nauty 的 `geng` 和支持 C++17 的编译器。三至十阶的 11,989,762 个连通图同构类共对应 12,134,404,752 个顶点子集。两种独立的精确算法在这些输入上全部一致。一般性证明不依赖有限枚举。
- 进入 `paper/` 目录，用 Tectonic 或 XeLaTeX 编译两份 .tex 主文件。两版均使用 STIX Two Text 和 STIX Two Math，中文使用 xeCJK 和 Fandol 宋体。[排版说明](paper/README.md)列出编译命令。

**贡献与状态。** 人工智能系统 OpenAI Codex 完成了证明推导、程序编写和论文起草。Xiaohan Wang 发起项目、确定研究方向并指导发布。本预印本尚未经过外部同行评审。形式化验证针对数学命题本身，不能决定研究优先权或原题库的收录状态。
