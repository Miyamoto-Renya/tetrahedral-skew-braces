# Pillar 3: 3+1D 스피너 초-대수, 고차 NOF · Gowers-$U^k$ 및 비-코시–슈바르츠 이론

> 대응 모듈: `TetrahedralSkewBraces/SpinorNOF/` (8개 모듈, 10,876줄, 공개 정리 386개 / 전체 507개, 감사 정리 158개)
> 단독 빌드 & 감사: `lake build TetrahedralSkewBraces.SpinorNOF && lake env lean audit/AuditSpinorNOF.lean`

### 3.8 3+1차원 스피너 경계 이상, $\mathbb{Z}/2$-등급 보손–스피너 초-대수, 비선형 증명 DAG 장애 및 3체 Gowers-$U^3$ 이론 (`SpinorSuperAlgebra.lean`)

임의의 군 $G$와 두 코사이클 공리 $\omega(1, x) = 0$, $\omega(g_1 g_2, x) = \omega(g_1, x) \oplus \omega(g_2, g_1^{-1} x g_1)$을 만족하는 **스피너 확장** `SpinorExtension G` 위에서 다음 보편 정리들을 임의의 군 $G$, 임의의 가닥 수 $L$, 임의의 DAG 크기 $N$, 임의의 $n \in \mathbb{N}$에 대해 전칭 증명한다.

- **정리 20 (`spinor_satisfies_TE`, `spinor_isTetrahedronCocycle`)**: 스피너 삼중점 사상 $T(x, y, z) = (z, x^{-1} y x, x)$와 가중치 $\omega_{\mathrm{spin}}(x, y, z) = \omega(x, y) \in \mathbb{F}_2$는 `SurfaceInvariants.IsTetrahedronCocycle`의 정확한 사면체 3-코사이클을 이룬다.
- **정리 21 (`openMovie_boundary_anomaly`, `closedLoop_weight_conj_invariant`, `Utw_mul`, `transferOp_intertwines_Utw`)**: 모든 열린 4D 무비 $M : \mathrm{Movie}\; L$과 모든 $g \in G$, $s \in G^L$에 대해 정확한 **3+1차원 경계 이상 항등식**
  $$w_M(g^{-1} s g) \oplus w_M(s) = \Omega_g(M(s)) \oplus \Omega_g(s), \qquad \Omega_g(s) := \bigoplus_{j=0}^{L-1} \omega(g, s_j)$$
  이 성립한다. 닫힌 궤도($M(s) = s$)에서는 경계 항이 정확히 상쇄되어 $w_M$이 켤레 불변이 되며, 열린 4D 전이 연산자 $\mathcal{T}_M$은 뒤틀린 대칭 표현 $(U_{\mathrm{tw}}(g) f)(s) := (-1)^{\Omega_g(s)} f(g^{-1} s g)$와 정확히 가환한다($\mathcal{T}_M \circ U_{\mathrm{tw}}(g) = U_{\mathrm{tw}}(g) \circ \mathcal{T}_M$).
- **정리 22 (`hadamard_bos_bos`, `hadamard_bos_spin`, `hadamard_spin_spin`, `mixed_hadamard_spinor_linear`, `spinorial_vanishes_at_obstructed`)**: 경계 상태 공간은 켤레 불변인 보손 부분공간 $\mathcal{A}_0^{\mathrm{bos}}$과 $U_{\mathrm{tw}}$-불변인 스피너 부분공간 $\mathcal{A}_1^{\mathrm{spin}}$의 정확한 **$\mathbb{Z}/2$-등급 아다마르 초-대수** $\mathcal{A}_0^{\mathrm{bos}} \oplus \mathcal{A}_1^{\mathrm{spin}}$를 이룬다:
  $$\mathcal{A}_0 \odot \mathcal{A}_0 \subseteq \mathcal{A}_0, \qquad \mathcal{A}_0 \odot \mathcal{A}_1 \subseteq \mathcal{A}_1, \qquad \mathcal{A}_1 \odot \mathcal{A}_1 \subseteq \mathcal{A}_0.$$
  특히 어떤 상태 $s \in G^L$이 **스피너 장애**(`IsObstructedTuple`: $g^{-1} s g = s$이면서 $\Omega_g(s) = 1$인 $g \in G$ 존재)를 가지면 모든 $f \in \mathcal{A}_1^{\mathrm{spin}}$에 대해 $f(s) = 0$이 강제된다.
- **정리 23 (`dag_soundness_grading`, `dag_bosonic_only_never_spinorial`, `dag_odd_spin_backbone`, `dag_spinor_vanishes_on_obstructed`)**: 임의의 DAG 재사용과 **무제한 반복 제곱(`had i i`)**, 선형결합, 열린 4D 무비를 모두 허용하는 비선형 4D 증명 DAG `GradedDAG G L N`에서:
  1. 보손 공리만으로는 어떤 크기의 비선형 DAG도 스피너 노드를 생성할 수 없다.
  2. 모든 홀수-패리티(스피너) 루트 $r$은 순수-스피너 제곱($\mathcal{A}_1 \odot \mathcal{A}_1$)이 한 번도 침투하지 않는 **홀수-스핀 등뼈 경로(Odd-Spin Backbone)**를 반드시 포함한다.
  3. 임의의 크기 $N$과 임의의 비선형 보손 반복 제곱을 동원하더라도 모든 홀수-패리티 노드는 모든 스피너-장애 튜플 $s$에서 항등적으로 $0$이 된다.
- **정리 24 (`nof_factorizable_iff_D3_zero`, `abelian_braid_nof_factorizable`, `D3_nonzero_implies_cubeNormSum_lt`, `nof_cylinder_cauchy_schwarz_gowers`, `cubeNormSum_tensor`, `nof_decomp_exp_lower_bound`)**: 실수 해석과 선택 공리 없이 순수 `Int`만으로 3체 이산 미분 $D_3(\varphi)$와 8-꼭짓점 큐브 합 `cubeNormSum` ($\|\Phi\|_{U^3}^8$의 정수 정규화)을 형식화하고, (i) 3자 NOF 인수분해 가능성 $\iff D_3 \equiv 0$, (ii) 가환군의 2-삼중점 브레이드는 항상 NOF-인수분해 가능, (iii) 단일 $D_3 \neq 0$ 증인이 `cubeNormSum + 2 ≤ (nx·ny·nz)²`를 강제함, (iv) 3중 코시–슈바르츠 부등식 $S^8 \le (n_x n_y n_z)^6 \cdot \mathrm{cubeNormSum}(\Phi)$, (v) 텐서곱 곱셈성 $\mathrm{cubeNormSum}(\Phi_1 \otimes \Phi_2) = \mathrm{cubeNormSum}(\Phi_1) \cdot \mathrm{cubeNormSum}(\Phi_2)$, 그리고 (vi) **임의의 $n \in \mathbb{N}$과 임의의 3자 NOF 실린더 분해 $D$에 대한 보편 지수 하한**
  $$\big((n_x n_y n_z)^2\big)^n \le W(D)^8 \cdot \big(\mathrm{cubeNormSum}(\Phi)\big)^n$$
  을 전칭 증명한다.

### 3.9 비가해 단순군 $A_5 = \mathrm{PSL}(2, 5)$ vs 가해 크완들 $Q_4 \subset A_4$ 5대 랜드마크 증인 (`A5SpinorWitnesses.lean`)

$60^3$ 전수 조사 없이 $\mathbb{F}_5$ 위 $2 \times 2$ 행렬 $\mathrm{SL}(2, 5)$(위수 120)와 정규 부호 절단 `isCanon`을 통해 $A_5 \cong \mathrm{PSL}(2, 5)$(위수 60) 및 `SpinorExtension A5`의 모든 군·코사이클 공리를 순수 대수적으로 증명하고, 케일리–해밀턴 정리(`trace_zero_iff_sq_neg_one`: $\mathrm{tr}(M) = 0 \iff M^2 = -I$)와 60원소 분할 완전성(`allA5_nodup`, `allA5_complete`)을 확립한 뒤 다음 5대 랜드마크 정리를 커널 검증한다.

| 랜드마크 | Lean 핵심 정리 | 증명된 내용 |
|---|---|---|
| 1. $C_{15}$ 전체 $Q_8$-장애 | `a5_C15_all_obstructed`, `a5_C15_dag_spinor_vanishes` | $A_5$의 15개 대합 $C_{15}$ 전원이 $Q_8 \le \mathrm{SL}(2, 5)$에 의해 스피너 장애를 가지므로, 임의 크기 $N$의 모든 홀수-패리티 비선형 DAG가 $C_{15}$ 전체에서 항등적으로 $0$ |
| 2. 전칭 $\forall m$ 클라인-4 장애 공식 | `a5_V4_tuple_obstructed_of_mixed_parity`, `a5_V4_obstructed_dag_vanishes`, `a5_V4_obstructed_count_universal` | 모든 $m \in \mathbb{N}$에 대해, $V_4 \setminus \{1\}$의 $m$-튜플 중 세 원소 출현 횟수의 홀짝성이 일치하지 않으면 항상 스피너 장애(모든 홀수-패리티 비선형 DAG 소멸)이며, 정확한 장애 개수가 $4 O(m) = 3(3^m - (-1)^m)$ (5개 서로소 $V_4$ 합산 시 $15(3^m - (-1)^m)/4$)임을 귀납법으로 전칭 증명 |
| 3. 불 보간 불가능 + 4D 3중 직교성 | `a5_three_movies_4d_orthogonal`, `a5_three_movies_full_classical_support`, `a5_no_boolean_interpolant_yet_4d_orthogonal` | 세 2-삼중점 열린 4D 무비 $M_A(C_{15}\times C_{20})$, $M_B(C_{15}\times C_{12a})$, $M_C(C_{20}\times C_{12a})$는 고전 지지집합이 225/225 전부 양수($M_B^{\mathrm{cl}} \equiv 12$, 고전 내적 54,000 / 43,200 / 72,000)여서 **고전 불 보간자가 존재할 수 없으나**, 4D 스피너 TQFT에서는 정확히 3중 상호 직교($\langle M_A | M_B \rangle = \langle M_B | M_C \rangle = \langle M_C | M_A \rangle = 0$, 자기 노름 $720, 3600, 900$) |
| 4. 보로메안 4D 스피너 UNSAT | `a5_borromean_spinor_unsat` | 명시적 삼중쌍 $(a, b, c) \in C_{15}^3$에 대해 세 쌍별 4D 대각합은 모두 SAT($\mathrm{Tr}(U_{\mathrm{tw}}(ab)) = \mathrm{Tr}(U_{\mathrm{tw}}(bc)) = \mathrm{Tr}(U_{\mathrm{tw}}(ca)) = 5$), 고전 삼중 대각합도 SAT($\mathrm{Tr}(U_0(abc)) = 4$)이나, 4D 스피너 삼중 대각합은 $Q_8$ 간섭으로 정확히 $0$($\mathrm{Tr}(U_{\mathrm{tw}}(abc)) = 0$) |
| 5. 가해 $Q_4$ 대 비가해 $A_5$ 4D $U^3$-상전이 & 지수 NOF 하한 | `q4Om_isQuandleCocycle`, `q4Om_not_coboundary`, `q4Braid_nof_factorizable`, `a5Braid_not_nof_factorizable`, `a5Braid_cubeNormSum_lt`, `a5Braid_exp_nof_lower_bound`, `solvable_Q4_vs_nonsolvable_A5_phase_transition` | 비자명 크완들 2-코사이클 `q4Om`을 갖는 가해 비가환 크완들 $Q_4 \subset A_4$의 2-삼중점 4D 브레이드는 $D_3 \equiv 0$으로 NOF-랭크 1로 완전 붕괴하는 반면, 비가해 단순군 $A_5$의 2-삼중점 4D 브레이드 `a5Braid`는 $D_3 \neq 0$으로 NOF 인수분해를 깨뜨리며 모든 $n \in \mathbb{N}$과 임의의 3자 NOF 분해 $D$에 대해 $11390625^n \le W(D)^8 \cdot 11390623^n$ 지수 하한을 강제함 |

### 3.10 보편 $\forall k \ge 1, \forall n \in \mathbb{N}$ 고차 $k$-자 NOF · Gowers-$U^k$ 정수 이론 및 4D 브레이드 리프팅 (`HigherSpinorNOF.lean`, `HigherA5Witnesses.lean`)

3체($k=3$) 이론을 **임의의 $k \in \mathbb{N}$**으로 완전 일반화하고, $k = 4$ 및 전칭 $\forall k \ge 2$ 상전이를 순수 Lean 4.16.0 코어에서 전칭 증명한다.

- **정리 25 (`nofk_factorizable_iff_DK_zero`, `DK_eq_false_of_two_coords`)**: 임의의 $k \ge 1$에 대해 명시적·구성적 뫼비우스-망원 분해 `nofkFactor`를 구성하여(선택 공리 0개) `IsNOFkFactorizable φ ↔ ∀ a b, DK k φ a b = false`를 증명하고, $k \ge 3$에서는 최대 2개 좌표에만 의존하는 모든 함수의 XOR 합이 $D_k \equiv 0$으로 붕괴함을 증명한다.
- **정리 26 (`nofk_cylinder_cauchy_schwarz_gowers`, `DK_nonzero_implies_cubeNormSumK_lt`, `cubeNormSumK_tensor`, `nofk_decomp_exp_lower_bound`)**: 순수 정수 재귀 정의 `cubeNormSumK`($\|\Phi\|_{U^k}^{2^k}$의 정수 정규화) 위에서 임의의 $k \ge 1$, $M, n, R \in \mathbb{N}$에 대해:
  $$S(k, \Phi, F)^{2^k} \le (M^k)^{2^k - 2} \cdot \mathrm{cubeNormSumK}(k, M, \Phi), \qquad \big((M^k)^2\big)^n \le W(D)^{2^k} \cdot \big(\mathrm{cubeNormSumK}(k, M, \Phi)\big)^n$$
  을 귀납법으로 전칭 증명한다.
- **정리 27 (`braid_swap_quadruple_DK_universal`, `sweep_braid_relation_DK_universal`, `abelian_sweep_DK_zero`)**:
  1. 임의의 크완들/군에서 **4D 브레이드 자기유사 스왑 사중쌍**($c(x_0, y_0) = x_1$, $c(x_0, y_1) = c(x_1, y_0)$, $c(x_1, y_1) = x_0$)과 검출쌍 $(w_0, w_1)$이 존재하면, 모든 $k \ge 2$에 대해 $(k-1)$-삼중점 4D 브레이드 `braidPhaseK`가 $D_k = \mathrm{true}$ 및 `¬ IsNOFkFactorizable`을 만족한다.
  2. 임의의 `SpinorExtension G`에서 위수-3 브레이드 관계 $g^2 = h^2 = 1,\; ghg = hgh$를 만족하는 대합쌍은 $\mathbb{F}_2[G]$에서 $(g + h)^3 = g + h$ 주기-2 멱등성을 강제하여, 모든 $k \ge 2$에 대해 4D 스피너 스위프 `sweepPhaseK`가 $D_k = \mathrm{true}$를 만족한다(반면 모든 가환군에서는 $k \ge 3$에서 `DK k ≡ false`로 붕괴).
- **정리 28 (`q4BraidK_all_k_collapse`, `a5Braid4_exp_nof4_lower_bound`, `a5BraidK_all_k_exp_nof_lower_bound`, `a5SweepK_all_k_exp_nof_lower_bound`, `solvable_Q4_vs_nonsolvable_A5_all_k_phase_transition`)**:
  - 가해 $Q_4 \subset A_4$는 `q4Conj`가 $\mathbb{F}_2$-선형이고 `q4Om`이 $\mathbb{F}_2$-차수 2(`q4Om_eq_deg2`)이므로 **모든 $k \ge 3$**에서 $D_k \equiv 0$ 및 NOF-$k$ 랭크 1로 완전 붕괴한다($k=4$: `q4Braid4_nof4_factorizable`).
  - 비가해 단순군 $A_5$는 커널 검증 자기유사 스왑 사중쌍 `(0, 2, 4, 13)`(이십면체 $D_5$ 코어)과 검출쌍 `(0, 5)`(전체 생성군 위수 60 = $A_5$)에 의해 **모든 $k \ge 2$와 모든 $n \in \mathbb{N}$**에서 `¬ IsNOFkFactorizable`과 무조건적 $k$-자 NOF 지수 하한
    $$\big((15^k)^2\big)^n \le W(D)^{2^k} \cdot \big((15^k)^2 - 2\big)^n$$
    을 강제하며, 특히 $k = 4$에서는 $2562890625^n \le W(D)^{16} \cdot 2562890623^n$을 확정한다. (단, 고정 $n$에 대해 $k$가 커질 때의 $1/2^k$ 지수 감쇠는 BNS 코시–슈바르츠 기법의 구조적 한계로 남아 있으며, 무제한 비대칭 $k = \omega(\log n)$ 돌파는 별도의 미해결 과제로 구분한다.)

### 3.11 비-코시–슈바르츠 4D 스피너-게이지 구멍-장애 · 홀짝-잠금 이론 및 $+k$-지수 증폭 (`SpinorGaugeNOF.lean`, `A5NonCSWitnesses.lean`)

3.10절의 BNS / Gowers-$U^k$ 코시–슈바르츠 엔진은 유계성($|F_j| \le 1$)에 의존하고 $k$-중 제곱 과정에서 $1/2^k$ 지수 감쇠를 필연적으로 겪는다. 본 절에서는 코시–슈바르츠 제곱과 유계성 가정을 **단 한 번도 사용하지 않는** 순수 대수-위상 불변량 기법인 **4D 스피너-게이지 구멍-장애 · 홀짝-잠금(Punctured-Obstruction & Parity-Locking)** 기법을 도입한다.

- **정리 29 (`gaugeNOFk_charge_conservation`, `gaugeNOFk_odd_k_parity_lock`, `gaugeNOFk_even_k_pure_spinor_iff`)**:
  임의의 `SpinorExtension G` 위에서 비유계(unbounded) 정수 함수 $F_j : G^k \to \mathbb{Z}$가 좌표 $j$를 무시하고(`IgnoresCoord j (F j)`) 나머지 $(k-1)$개 가닥 위에서 $\mathbb{Z}/2$ 게이지 전하 $p_j \in \mathrm{Bool}$을 가질 때($F_j(g \cdot v) = (-1)^{p_j \wedge \Omega_g^{(-j)}(v)} F_j(v)$):
  1. 원통 $C(v) = \prod_{j=0}^{k-1} F_j(v)$의 전역 켤레 변환은 정확한 유효 가닥 전하 $q_i = (\bigoplus_j p_j) \oplus p_i$를 따른다.
  2. **모든 홀수 $k = 2m + 1$**에서 $\bigoplus_i q_i \equiv \mathrm{false}$로 잠겨 있으므로, 순수 스피너 원통($\forall i,\, q_i = \mathrm{true}$)은 **절대 존재할 수 없다**.
  3. **모든 짝수 $k = 2m$**에서 순수 스피너 전하($\forall i,\, q_i = \mathrm{true}$)는 **모든 플레이어가 스피너인 경우($\forall j,\, p_j = \mathrm{true}$)**와 정확히 동치이다.
- **정리 30 (`gaugeNOFk_spinor_player_vanishes`, `gaugeNOFk_sum_impossible_universal`, `gaugeNOFk_pure_spinor_sum_impossible_universal`, `algDag_gaugeNOFk_impossibility`)**:
  플레이어 $j$가 좌표 $j$를 무시하므로, $v_j$를 고정할 필요 없이 오직 $v^{(-j)}$만 고정하면서 $\Omega_{g_j}^{(-j)}(v) = \mathrm{true}$인 약-구멍 안정화 원소 $g_j \in G$가 존재하기만 해도($\mathrm{IsPuncturedObstructedAt}\; k\; j\; v$) 모든 스피너 플레이어는 유계성 가정 없이 강제로 $F_j(v) = 0$이 된다. 또한 `IsAllPuncturedObstructed`와 `IsGloballyAnomalyActive`($\exists h \in G,\; \Omega_h(v) = \mathrm{true}$)는 모두 정확한 $G$-궤도 불변량이다. 따라서 두 성질을 동시에 만족하는 임의의 $v$에서:
  1. 임의 크기 $R$의 비유계 혼합(보손 + 스피너) `GaugeNOFkSum`이 $\mathcal{A}_1^{\mathrm{spin}}$에 속하면 반드시 $v$에서 $0$이 된다.
  2. 무제한 비선형 아다마르 곱셈, 반복 제곱(`i1 = i2`), DAG 보조정리 재사용을 허용하는 임의 크기 $N$의 $\mathbb{Z}/2$-등급 증명 DAG `GaugeNOFDAG`의 모든 홀수-패리티 뿌리 역시 $v$의 전체 $G$-궤도 위에서 항등적으로 $0$이 된다.
- **정리 31 (`spinorOrbitState_isSpinorial`, `spinorOrbitState_self_pos`, `nonCS_punctured_spinor_defect_exp_k`, `nonCS_mixed_bosonic_spinorial_tradeoff`)**:
  1. 임의의 유한 `FiniteSpinorGroup G` 위에서 레이놀즈 궤도 상태 $\Psi_{v_0}(v) := \sum_{x \in G} (-1)^{\Omega_x(v)} \mathbf{1}[x \cdot v = v_0]$는 보편적으로 $\mathcal{A}_1^{\mathrm{spin}}(G, k)$에 속하며, 임의의 비장애 튜플 $v_0$에서 $\Psi_{v_0}(v_0) = |C_G(v_0)| \ge 1$로 엄밀히 비영이다.
  2. **대칭 가정이 전혀 없는 임의의(non-equivariant) $k$-자 NOF 분해 $D$**에 대해, 각 플레이어의 구멍 스피너 결함이 $\delta$ 이하이면 코시–슈바르츠 없이 직접
     $$2^k \cdot |T(v)| \le W(D) \cdot \delta^k \qquad (\text{척도 } M:\; (2M)^k \cdot |\Psi(v)| \le W(D) \cdot \delta^k)$$
     가 성립한다. BNS의 $1/2^k$ 감쇠와 정반대로 플레이어 수 $k$가 **양의 지수 $+k$**로 하한을 증폭한다! 또한 임의의 비대칭 분해를 근사-보손($\delta_B$)과 근사-스피너($\delta_S$)로 임의 분할할 때 $2 \cdot 2^k |T(v)| \le 2^k W_B \delta_B + 2 W_S \delta_S^k$가 성립한다.
- **정리 32 ($A_5$ 6대 비-코시–슈바르츠 랜드마크, `A5NonCSWitnesses.lean`)**:
  - `a5_all_odd_k_gaugeNOFk_impossible_universal` / `a5_all_odd_k_nonlinear_dag_gaugeNOFk_impossible_universal`: 모든 홀수 $k = 2m + 3 \ge 3$의 $(3^k - 3)/4$개 클라인-4 비장애 튜플 전체에서 $\Psi_t(v_t) = 4 \neq 0$이나, 임의 크기 $R$의 비유계 혼합 `GaugeNOFkSum`과 임의 크기 $N$의 무제한 반복 제곱 비선형 `GaugeNOFDAG` 표현이 모두 불가능하다.
  - `a5_k2_gaugeNOFk_impossible`: $k = 2$에서도 비가환 대합쌍 $(v_0, w) \in C_{15}^2$의 약-구멍 장애를 통해 $\Psi(v_0, w) = 1 \neq 0$이나 비유계 혼합 `GaugeNOFkSum`과 `GaugeNOFDAG`가 모두 불가능하다.
  - `a5_all_even_k_pure_spinor_gaugeNOFk_impossible_universal`: 모든 짝수 $k = 2m + 2 \ge 2$의 $(3^k + 3)/4$개 비장애 튜플에서 $\Psi_t(v_t) = 4 \neq 0$이나 순수 스피너 게이지-NOF 합이 모두 $0$으로 소멸한다.
  - `a5_nonCS_exp_k_amplification_all_k` / `a5_nonCS_exp_2powk_half_defect_all_k` / `a5_nonCS_mixed_tradeoff_all_odd_k`: 모든 $k = m + 2 \ge 2$에서 $4(2M)^k \le W(D)\,\delta^k$ (특히 $M = 2, \delta = 2$, 즉 모든 플레이어에 50% 게이지-대칭 파괴를 허용해도 **$4 \cdot 2^k \le W(D)$**) 및 모든 홀수 $k = 2m + 3$에서 $8 \cdot 2^k \le 2^k W_B \delta_B + 2 W_S \delta_S^k$가 성립한다.
  - `abelian_vs_A5_nonCS_structural_separation`: 모든 가환군(자명 켤레)에서는 비장애 + 전역 이상 활성 튜플 집합이 **모든 $k$에서 공집합**인 반면, 비가해 $A_5$에서는 모든 홀수 $k = 2m + 3$에서 정확히 $(3^k - 3)/4 > 0$개의 동시 증인이 존재한다.
  - **정확한 증명 범위와 미해결 경계**: 본 절의 정리들은 (i) 비유계 게이지-공변 $k$-자 NOF 합 및 비선형 `GaugeNOFDAG`에 대한 전칭 불가능성과, (ii) 임의 비대칭(non-equivariant) $k$-자 NOF 분해에 대한 $+k$-지수 결함-가중치 트레이드오프를 무조건적으로 확립한다. 반면 게이지 결함 $\delta_B, \delta_S$에 아무런 상한도 두지 않는 완전 무제한 비대칭 $k = \omega(\log n)$ 유계 NOF 하한(및 $\mathrm{P} \not\subseteq \mathrm{ACC}^0$)은 여전히 미해결 문제로 엄격히 구분한다.

### 3.12 점별 가정을 제거한 평균-경우 · 비유계 $\ell_0$-희소성 · 무대칭 레이놀즈-푸리에 이론 (`SpinorAverageNOF.lean`, `A5AverageNonCSWitnesses.lean`)

3.11절의 점별(pointwise) 결함 조건을 완전히 제거하여, **개별 점에서의 임의 치팅을 허용하는 전역 $\ell_k$-평균 하한**, **진폭·가중치 상한이 전혀 없는 비유계 $\ell_0$-희소성 지수 랭크 하한**, 그리고 **대칭 가정이 전혀 없는 임의의 NOF 플레이어에 대한 보편 레이놀즈-스피너 소멸 법칙**을 순수 Lean 4.16.0 코어에서 전칭 증명한다.

- **정리 33 (순수 `Nat` $k$-변수 AM–GM, `amgm_nat_power_all`, `amgm_nat_prod_le_sum_pow`)**:
  실수 해석·Mathlib·선택 공리 없이 코시 전후방 귀납법(2배화 + 분모 없는 정확한 하향 귀납 $k+1 \to k$)으로 모든 $k \ge 1$과 $a : \mathrm{Fin}\; k \to \mathbb{N}$에 대해
  $$k^k \prod_{j=0}^{k-1} x_j \le \Bigl(\sum_{j=0}^{k-1} x_j\Bigr)^k, \qquad k \cdot \prod_{j=0}^{k-1} a_j \le \sum_{j=0}^{k-1} a_j^k$$
  을 순수 `Nat`에서 구성적으로 증명한다.
- **정리 34 (무대칭 레이놀즈-스피너 소멸 & 정준 게이지-파괴 분해, `nonEquiv_player_reynolds_spinor_vanishes`, `nonEquiv_player_canonical_decomp`, `nonEquiv_bosShadow_anomalyDiff_vanishes`)**:
  게이지 대칭이나 유계성을 전혀 가정하지 않은 **임의의 NOF 플레이어** $F_j : G^k \to \mathbb{Z}$ (`IgnoresCoord j F_j`)에 대해, 임의의 구멍-장애 점 $v$에서 4D 스피너 레이놀즈 푸리에 계수가 항등적으로 소멸한다:
  $$\sum_{g \in G} (-1)^{\Omega_g^{(-j)}(v)}\, F_j(g \cdot v) = 0.$$
  또한 $|G|\,F_j = \Pi_j^{\mathrm{bos}} F_j + R_j$로 정준 분해되며, 임의 원통의 보손 그림자 $\prod_j \Pi_j^{\mathrm{bos}} F_j$는 모든 전역 이상 차분 $\Delta_h(f)(v) = f(v) - f(h \cdot v)$에서 항등적으로 $0$으로 소멸한다(반면 $\Delta_h(\Psi)(v) = 2\,\Psi(v)$).
- **정리 35 (전역 $\ell_k$-평균 $+k$-지수 증폭 & 비유계 $\ell_0$-희소성 랭크 하한, `nonCS_avg_lk_mean_scaled_exp_k`, `nonCS_avg_mixed_bosonic_spinorial_tradeoff`, `nonCS_unbounded_sparsity_rank_lower_bound`)**:
  임의의 $N$개 구멍-장애 튜플 $v_0, \dots, v_{N-1}$ 위에서, 대칭 가정이 전혀 없는 임의의 $k$-자 NOF 분해 $D$에 대해:
  1. 각 원통의 **전역 $\ell_k$-평균 결함**만 $\le \bar{\delta}$이면(개별 점의 임의 치팅 허용) $(2M)^k |\sum_t \Psi(v_t)| \le W(D) \cdot N \cdot \bar{\delta}^k$.
  2. 진폭·$\ell_1$ 가중치에 **아무런 상한도 없는 비유계 분해**에서도, 모든 $v_t$에서 $T(v_t) \neq 0$이고 각 원통의 한 플레이어가 최대 $s$개 점에서만 게이지 대칭을 깨면 $N \le R \cdot s$.
- **정리 36 ($A_5$ 전역 다중-궤도 상태 $\Phi_k$와 5대 전칭 $\forall k \ge 2$ 랜드마크, `A5AverageNonCSWitnesses.lean`)**:
  4-패리티 재귀 생성기 `v4ParityLists`로 정준 단면 $\mathcal{U}_k^{(0)} = \{t \in \{0,1,2\}^k : t_0 = 0,\; p_0 = p_1 = p_2\}$을 구성하여 $4|\mathcal{U}_k^{(0)}| = 3^{k-1} + (-1)^k$ (`cardU0_closed_form`), 중복 없음(`listU0_nodup`), 그리고 모든 $N_k = (3^{k-1} + (-1)^k)/4$개 $A_5$-궤도의 완전한 서로소성(`a5_u0Vec_orbits_disjoint`)을 증명한다. 다중-궤도 4D 스피너 상태 $\Phi_k := \sum_{u \in \mathcal{U}_k^{(0)}} \Psi_u \in \mathcal{A}_1^{\mathrm{spin}}(A_5, k)$는 전 $N_k$개 궤도에서 정확히 $\Phi_k(u_t) = 4$를 취하며(`a5MultiOrbitState_eval_four`):
  - **전역 $\ell_k$-평균 $+k$-증폭** (`a5_global_multi_orbit_avg_lk_exp_k_all_k`, `a5_global_multi_orbit_avg_2powk_all_k`): 모든 $k \ge 2$에서 $4(2M)^k \le W(D)\,\bar{\delta}^k$ (50% 평균 결함 허용 시 $4 \cdot 2^k \le W(D)$!).
  - **비유계 $\ell_0$-희소성 지수 랭크 하한** (`a5_global_multi_orbit_unbounded_sparsity_exp_rank`): 모든 $k \ge 2$에서 진폭·가중치 무제한 분해에 대해 **$3^{k-1} + (-1)^k \le 4 R s$** ($R = \Omega(3^k / s)$!).
  - **전역 평균 혼합 트레이드오프** (`a5_global_multi_orbit_avg_mixed_tradeoff_all_odd_k`): 모든 홀수 $k = 2m + 3$에서 $8 \cdot 2^{2m+3} \le 2^{2m+3} W_B \bar{\delta}_B + 2 W_S \bar{\delta}_S^{2m+3}$ (양쪽 모두 점별 가정 없음!).
  - **비선형 DAG 전 궤도 동시 소멸** (`a5_global_multi_orbit_dag_vanishes_all_orbits`): 임의 크기 `GaugeNOFDAG`가 $N_{2m+3} = (3^{2m+2} - 1)/4$개 전 궤도에서 동시에 $0$으로 소멸한다.
  - **정확한 미해결 경계**: 전역 $\ell_k$-평균 결함 $\bar{\delta}$, 평균 보손 변동 $\bar{\delta}_B$, 또는 대칭 파괴 지지집합 크기 $s$에 아무런 제한도 두지 않는 완전 무제한 비대칭 $k = \omega(\log n)$ NOF 하한($\mathrm{P} \not\subseteq \mathrm{ACC}^0$)은 여전히 미해결 문제로 엄격히 구분한다.
