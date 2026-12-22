# Gaussian rounding for weighted two-qubit projectors

## Source statements

Ojas Parekh and Kevin Thompson, [Beating Random Assignment for Approximating Quantum 2-Local Hamiltonian Problems, arXiv:2012.12347v1](https://arxiv.org/pdf/2012.12347v1), pp. 9 and 16. The two statements read as follows, with displays typeset in Markdown.

> Conjecture 3. (Informal) Our rounding algorithm achieves approximation ratio:
> \[
> \alpha(k)=\begin{cases}0.498&\text{if }k=1\\0.653&\text{if }k=2\\0.821&\text{if }k=3.\end{cases}
> \]

> Conjecture 12. Algorithm 9 constitutes a randomized \(\beta(k)\) approximation algorithm for strictly quadratic projectors where
> \[
> \beta(k)=\begin{cases}0.498&\text{if }k=1\\0.653&\text{if }k=2\\0.821&\text{if }k=3.\end{cases}\tag{16}
> \]

We use the expected lower-bound convention of Theorems 10 and 11 and the minimum-rank convention of Problem 6. The separate qualitative suggestion about the hardest instances is outside these two statements.

## Definitions

Let \(I\) denote an identity of the required size and let
\[
 \sigma_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 \sigma_2=\begin{pmatrix}0&-i\\i&0\end{pmatrix},\qquad
 \sigma_3=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
Write \(v\cdot\sigma=\sum_{a=1}^3 v_a\sigma_a\). A state is a positive semidefinite Hermitian matrix of trace one. An orthogonal projector satisfies \(P=P^*=P^2\). A two-qubit projector is strictly quadratic if all coefficients of \(\sigma_a\otimes I,I\otimes\sigma_a\) in its Pauli expansion vanish.

Take any integer \(n\ge 1\), \(k\in\{1,2,3\}\), and finite multiset of edges \(e=(i,j)\) on distinct sites among \(1,\ldots,n\). Each has weight \(w_e\ge0\) and an orthogonal projector \(P_e\) on \(\mathbb C^2\otimes\mathbb C^2\) of rank **at least** \(k\). Let \(H=\sum_e w_e P_e^{(i,j)}\) act on \((\mathbb C^2)^{\otimes n}\), extending by identity elsewhere.

The semidefinite program (SDP) of Problem 7 maximizes \(\sum_e w_e\operatorname{Tr}(P_e\rho_e)\) over two-qubit states \(\rho_e\) and a real positive semidefinite matrix \(M\) indexed by \(0\) and \((i,a)\), \(1\le a\le3\). Require \(M_{00}=1\), \(M_{ia,ib}=\delta_{ab}\), and, on every edge,
\[
 M_{0,ia}=\operatorname{Tr}(\rho_e(\sigma_a\otimes I)),\quad
 M_{0,jb}=\operatorname{Tr}(\rho_e(I\otimes\sigma_b)),\quad
 M_{ia,jb}=\operatorname{Tr}(\rho_e(\sigma_a\otimes\sigma_b)),
\]
where the trace pairs the state with the indicated tensor product. Denote the optimum by \(V\).

Given any feasible solution, sample a centered real Gaussian \((W,X_1,\ldots,X_n)\) with covariance \(M\), with \(W\) scalar and \(X_i\in\mathbb R^3\). Set
\[
 \theta_i=\operatorname{sign}(W)X_i/\|X_i\|,\qquad
 R=\bigotimes_i (I+\theta_i\cdot\sigma)/2 .
\]
Choose any unit vector on a null event of undefined normalization or sign. Algorithm 9 uses an optimal feasible solution.

Define \(c=8/(9\pi)\) and, for \(0\le x\le1\),
\[
 f(x)= c x\sum_{j=0}^\infty
 \frac{(1/2)_j^2}{(5/2)_j\,j!}x^{2j},
 \qquad (a)_j=\prod_{\ell=0}^{j-1}(a+\ell).
\]
An empty product is one. Set \(B_1=0.498,\ B_2=1-\tfrac12\log 2,\ B_3=(3+3f(1/3))/4\), using the natural logarithm.

## Theorem

For every instance above and **every feasible solution**, each edge satisfies
\[
 \mathbb E\operatorname{Tr}(P_e^{(i,j)}R)\ \ge\
 B_k\operatorname{Tr}(P_e\rho_e),\qquad
 0.653<B_2<0.654,
 \quad 0.821<B_3<0.822.
\]
In particular Algorithm 9 has
\(\mathbb E\operatorname{Tr}(HR)\ge B_k V\ge B_k\lambda_{\max}(H)\).

For strictly quadratic projectors one may replace these constants by
\[
 C_1=\min_{0\le x\le 1}\frac{1+3f(x)}{1+3x},\qquad
 C_2=B_2,\qquad C_3=B_3.
\]
These are the largest possible uniform constants for the strictly quadratic **feasible-solution edge inequality**. In particular \(C_1>0.4986\).

For \(k=2,3\), \(B_k\) is sharp in both classes even against \(\lambda_{\max}(H)\) when the guarantee must hold for every optimal SDP solution. With two qubits and one unit-weight edge, equality holds at \(\rho_e=P_e/k\) for the following choices:
\[
 P_2=(I+\sigma_1\otimes\sigma_1)/2,\qquad
 P_3=I-|\Psi_-\rangle\langle\Psi_-|,\quad
 |\Psi_-\rangle=(|01\rangle-|10\rangle)/\sqrt2 .
\]
Here \(P_e=P_k\) and \(M\) is specified by the moment constraints above.

For rank one, the general **feasible-solution** edge constant is strictly smaller than \(C_1\). Define
\[
 |\psi(v)\rangle=\sqrt{(1+v)/2}\,|00\rangle+
                   \sqrt{(1-v)/2}\,|11\rangle,\qquad
 L(v)=|\psi(v)\rangle\langle\psi(v)|,\quad 0\le v\le1.
\]
On a single edge, \(\rho_e=L(12/37)\) and \(P_e=L(28/197)\) give
\[
 \mathbb E\operatorname{Tr}(P_e R)<0.4983\operatorname{Tr}(P_e\rho_e).
\]
This comparison concerns a feasible input to rounding and makes no sharpness claim for rank one at an SDP optimum.
