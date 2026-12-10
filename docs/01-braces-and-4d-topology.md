# Tetrahedral Skew Braces and Matrix-Free Upper-Triangular Brace Towers for Zamolodchikov's Tetrahedron Equation

## 1. 개요 및 핵심 결과

이 문서는 비가환 양측 스큐 브레이스(two-sided skew brace) $(B, \boxplus, \circ)$ 위에 두 가지 새 구조를 구축하고, 이를 순수 Lean 4.16.0 커널(Mathlib 미사용, 외부 공리 0개, `sorry` 0개, `Classical.choice` 0개)에서 전칭 정리로 형식 증명한 결과를 기술한다.

1. **비가환 행렬-독립 상삼각 브레이스 탑(Upper-Triangular Skew-Brace Tower) $\mathcal{G}_n(B)$**: 환(ring) 구조와 덧셈 가환성 없이, 임의의 자연수 $n \in \mathbb{N}$과 임의의 테트라헤드랄 스큐 브레이스 $B$에 대해 $n \times n$ 상삼각 스큐 브레이스 $\mathcal{G}_n(B)$를 구성하고, 이것이 테트라헤드랄 스큐 브레이스 범주 위의 자기함자(endofunctor)임을 증명한다.
2. **육중 동치 정리(Six-Way Universal Equivalence Theorem)**: 임의의 양측 스큐 브레이스 $(B, \boxplus, \circ)$에 대해, 좌우 자기동형사상의 가환성($\lambda_a \circ \mu_c = \mu_c \circ \lambda_a$), 스타 곱의 중심성($B \star B \subseteq Z(B, \boxplus)$), 이중가군 브레이스 $\mathcal{G}_3(B)$의 결합법칙, 사상 $\Phi, \Psi : B^3 \to B^3$의 **자몰로치코프 사면체 방정식(Zamolodchikov Tetrahedron Equation)** 충족, 그리고 **비가환 사면체 바이크완들(tetrahedral biquandle) 공리** 충족이 서로 논리적으로 동치임을 증명한다(`six_way_equivalence`).
3. **2단계 멱영 테트라헤드랄 스큐 브레이스 위의 $\mathbb{Z}^2$-족 $\Theta_{k,m} = \Phi^k \circ \Psi^m$**: $[B, B]_+ \subseteq Z(B, \boxplus)$ 및 $(a \star b) \star c = 0$ 조건에서 $\Phi$와 $\Psi$가 가환하며, 모든 $(k, m) \in \mathbb{Z}^2$에 대해 $\Theta_{k,m}$이 전단사·3좌표 비퇴화·사면체 방정식의 해임을 증명한다. 또한 무한 특성 0 비가환 모형 $H_3(\mathbb{Z}) \times U_3(\mathbb{Z})$ 위에서 모든 $k \neq 0, m \neq 0$에 대해 세 좌표가 모두 비자명하게 이동($u \neq x, v \neq y, w \neq z$)하며 $\mathbb{Z}^2$-작용이 충실(faithful)함을 증명한다.
4. **보편 사면체 3-코사이클과 4차원 매듭 곡면(2-브레이드) 상태합 위상 불변량**: 임의의 2단계 테트라헤드랄 스큐 브레이스 위에서 모든 `DeadInvariant` 3-코체인이 전체 $\mathbb{Z}^2$-족 $\Theta_{k,m}$의 보편 사면체 3-코사이클임을 증명하고(`deadInvariant_isTetrahedronCocycle`), 3단계 테트라헤드랄 브레이스의 삼중 스타 코사이클 $(x \star y) \star z$가 $\Phi$의 보편 코사이클임을 증명한다(`tripleStar_isTetrahedronCocycle_Phi`). 나아가 4차원 2-브레이드 무비 동치(`ClosedMovieEquiv`)에 대한 가중 상태합 불변성(`surfaceStateSum_invariant`)과 삼중점 장애 정리(`triplePoint_obstruction_of_nonzero_weight`)를 확립하고, 위수 27 비가환 하이젠베르크 브레이스 $H_3(\mathbb{F}_3)$와 3좌표 혼합 사상 $\Theta_{1,1}$로 **오엽 매듭($5_1$) 위 4차원 매듭 2-토러스의 엄밀한 비가역성($27^7 = 10{,}460{,}353{,}203$ 상태의 정확한 다항식 $2727 + 216 t + 1188 t^2 \neq 2727 + 1188 t + 216 t^2$)과 삼중점 장애, 그리고 비가환성 + 3좌표 혼합 시너지 분리**를 순수 Lean 4 커널에서 증명한다.
5. **3+1차원 스피너 경계 이상 대수, 비선형 증명 DAG 홀수-스핀 등뼈 장애, 및 가해/비가해 4D Gowers-$U^3$ 상전이 이론**: 임의의 4차원 스피너 확장 `SpinorExtension G` 위에서 열린 4D 무비의 **보편 경계 이상 법칙**(`openMovie_boundary_anomaly`), 뒤틀린 대칭 표현을 얽는 전이 연산자(`transferOp_intertwines_Utw`), 정확한 $\mathbb{Z}/2$-등급 보손–스피너 초-대수 $\mathcal{A}_0^{\mathrm{bos}} \oplus \mathcal{A}_1^{\mathrm{spin}}$, 무제한 반복 제곱과 DAG 재사용을 허용하는 비선형 4D 증명 DAG의 **홀수-스핀 등뼈 장애 정리**(`dag_odd_spin_backbone`, `dag_spinor_vanishes_on_obstructed`), 그리고 순수 정수 구성적 3체 Gowers-$U^3$ 코시–슈바르츠 이론(`nof_cylinder_cauchy_schwarz_gowers`, `nof_decomp_exp_lower_bound`)을 확립한다. 이를 비가해 단순군 $A_5 = \mathrm{PSL}(2, 5)$의 보편 중심 확장 $\mathrm{SL}(2, 5) \to A_5$와 가해 4면체 크완들 $Q_4 \subset A_4$에 적용하여 5대 랜드마크 증인을 순수 Lean 4 커널에서 증명한다.

---

## 2. 정의

### 2.1 양측 스큐 브레이스와 테트라헤드랄 스큐 브레이스

집합 $B$ 위의 두 군 구조 $(B, \boxplus, 0, \ominus)$와 $(B, \circ, 0, (\cdot)^{-1_\circ})$가 같은 항등원 $0$을 공유하고 모든 $a, b, c \in B$에 대해
$$a \circ (b \boxplus c) = ((a \circ b) \boxplus (\ominus a)) \boxplus (a \circ c), \qquad (a \boxplus b) \circ c = ((a \circ c) \boxplus (\ominus c)) \boxplus (b \circ c)$$
를 만족할 때 $(B, \boxplus, \circ)$를 **양측 스큐 브레이스(two-sided skew brace)**라 한다([Basic.lean](../TetrahedralSkewBraces/Braces/Basic.lean#L25-L45)). 두 군 모두 가환성을 가정하지 않는다.

좌·우 작용과 스타 곱을 다음과 같이 정의한다.
$$\lambda_a(b) := (\ominus a) \boxplus (a \circ b), \qquad \mu_b(a) := (a \circ b) \boxplus (\ominus b), \qquad a \star b := ((\ominus a) \boxplus (a \circ b)) \boxplus (\ominus b).$$

**정의 (테트라헤드랄 스큐 브레이스).** 양측 스큐 브레이스 $(B, \boxplus, \circ)$가 모든 $a, b, x \in B$에 대해
$$(a \star b) \boxplus x = x \boxplus (a \star b)$$
를 만족할 때 **테트라헤드랄 스큐 브레이스(tetrahedral skew brace)**라 한다([Basic.lean](../TetrahedralSkewBraces/Braces/Basic.lean#L345-L347)).

### 2.2 사면체 브레이스 사상 $\Phi, \Psi$

임의의 양측 스큐 브레이스 $(B, \boxplus, \circ)$ 위에서 좌·우 사면체 사상 $\Phi, \Psi : B^3 \to B^3$을 다음과 같이 정의한다([TetrahedronMap.lean](../TetrahedralSkewBraces/Braces/TetrahedronMap.lean#L96-L115)).
$$\Phi(x, y, z) := \big(u,\; u^{-1_\circ} \circ (y \circ x),\; z\big), \qquad u := \mu_{z^{-1_\circ}}(\lambda_y(x)),$$
$$\Psi(x, y, z) := \big(x,\; (z \circ y) \circ w^{-1_\circ},\; w\big), \qquad w := \lambda_{x^{-1_\circ}}(\mu_y(z)).$$

$z = 0$ 절편에서 $\mu_0 = \mathrm{id}$이므로 $\Phi(x, y, 0) = (r_{\mathrm{GV}}(x, y), 0)$이 되며, 여기서 $r_{\mathrm{GV}}(x, y) = (\lambda_y(x),\; \lambda_y(x)^{-1_\circ} \circ y \circ x)$는 Guarnieri–Vendramin의 2차원 양–백스터 해이다.

사상 $T : B^3 \to B^3$가 **집합론적 자몰로치코프 사면체 방정식(set-theoretic Zamolodchikov tetrahedron equation)**을 만족한다는 것은 $B^6$ 위에서
$$T_{356} \circ T_{246} \circ T_{145} \circ T_{123} = T_{123} \circ T_{145} \circ T_{246} \circ T_{356}$$
이 성립함을 뜻한다([TetrahedronMap.lean](../TetrahedralSkewBraces/Braces/TetrahedronMap.lean#L64-L68)).

---

## 3. 형식 증명된 주요 정리

아래의 모든 정리는 `Type u` 위의 임의의 구조(유한·무한, 가환·비가환)에 대한 전칭 정리이며, 순수 Lean 4.16.0 커널에서 검증되었다.

### 3.1 보편 켤레-교환자 항등식과 교환자 소멸 정리 (`Basic.lean`)

- **정리 1 (`lam_mu_eq_conj`)**: 임의의 양측 스큐 브레이스 $B$와 모든 $a, b, c \in B$에 대해
  $$\lambda_a(\mu_c(b)) = \big((a \star c) \boxplus \mu_c(\lambda_a(b))\big) \boxplus (\ominus(a \star c)).$$
- **정리 2 (`bicommuting_iff_star_central`)**: 임의의 양측 스큐 브레이스 $B$에서
  $$(\forall a, b, c \in B,\; \lambda_a(\mu_c(b)) = \mu_c(\lambda_a(b))) \iff (\forall a, c, x \in B,\; (a \star c) \boxplus x = x \boxplus (a \star c)).$$
- **정리 3 (`star_add_right`, `star_add_left`, `star_assoc`)**: 임의의 테트라헤드랄 스큐 브레이스 $B$에서 $\star$는 양쪽 덧셈에 대해 분배법칙과 결합법칙 $(a \star b) \star c = a \star (b \star c)$를 만족한다.
- **정리 4 (`star_comm_right`, `star_comm_left`, `lam_apply_conj`, `mu_apply_conj`)**: 임의의 테트라헤드랄 스큐 브레이스 $B$에서 모든 덧셈 교환자 $[x, y]_+ := (\ominus x) \boxplus (\ominus y) \boxplus x \boxplus y$는 양측에서 $\star$를 소멸시키며($a \star [x, y]_+ = [x, y]_+ \star a = 0$), $\lambda_a$와 $\mu_a$는 덧셈 켤레 작용 $\mathrm{bconj}_g(x) := (\ominus g) \boxplus x \boxplus g$와 가환한다.
- **정리 5 (`instOppTetrahedral`)**: 반대 브레이스 $\mathrm{Opp}(B) = (B, \boxplus^{\mathrm{op}}, \circ^{\mathrm{op}})$는 테트라헤드랄 스큐 브레이스 성질을 보존하며 $\lambda$와 $\mu$, $\Phi$와 $\Psi$를 정확히 맞바꾼다.

### 3.2 비가환 상삼각 브레이스 탑 $\mathcal{G}_n(B)$ (`UpperTriangularTower.lean`)

임의의 양측 스큐 브레이스 $B$ 위에서 $\mathcal{G}_3(B) = B^3$의 이중가군 곱을
$$(a_1, b_1, d_1) \bullet (a_2, b_2, d_2) := \big(a_1 \circ a_2,\; \mu_{d_2}(b_1) \boxplus \lambda_{a_1}(b_2),\; d_1 \circ d_2\big)$$
로 정의한다.

- **정리 6 (`BimoduleTriple.bimodule_assoc_iff_bicommuting`, `bimodule_assoc_iff_star_central`)**: 임의의 양측 스큐 브레이스 $B$에서 $\bullet$의 결합법칙은 $\lambda_a \circ \mu_c = \mu_c \circ \lambda_a$ 및 $B \star B \subseteq Z(B, \boxplus)$와 동치이다.
- **정리 7 (`BimoduleTriple.lax3_exact_factorization`)**: 테트라헤드랄 스큐 브레이스 $B$에서 세 단사 군 준동형 $\iota_{12}(x) = (x, x, 0)$, $\iota_{13}(y) = (y, 0, 0)$, $\iota_{23}(z) = (0, 0, z) : (B, \circ) \hookrightarrow (\mathcal{G}_3(B), \bullet)$에 대해
  $$\iota_{12}(u) \bullet \iota_{13}(v) \bullet \iota_{23}(w) = \iota_{23}(z) \bullet \iota_{13}(y) \bullet \iota_{12}(x) \iff (u, v, w) = \Phi(x, y, z).$$
- **정리 8 (`UpperTri.instTetrahedralSkewBrace`)**: 임의의 $n \in \mathbb{N}$과 임의의 테트라헤드랄 스큐 브레이스 $B$에 대해, $n \times n$ 상삼각 배열 $\mathcal{G}_n(B) = \mathrm{UpperTri}\; n\; B$ 위에 성분별 $\boxplus$와 대각 $(X \circ_{\mathcal{G}} Y)_{ii} = X_{ii} \circ Y_{ii}$, 순상삼각($i < j$)
  $$(X \circ_{\mathcal{G}} Y)_{ij} := \Big(\mu_{Y_{jj}}(X_{ij}) \boxplus \sum_{i < k < j} (X_{ik} \star Y_{kj})\Big) \boxplus \lambda_{X_{ii}}(Y_{ij})$$
  및 초대각 거리 $j - i$에 대한 구성적 귀납 역원을 부여하면 $\mathcal{G}_n(B)$는 테트라헤드랄 스큐 브레이스를 이룬다.
- **정리 9 (`UpperTri.mapHom`, `mapHom_id`, `mapHom_comp`, `nonabelian_of_nonabelian`)**: $\mathcal{G}_n$은 테트라헤드랄 스큐 브레이스 범주 위의 자기함자이며, $n \ge 1$일 때 $(B, \boxplus)$의 비가환성을 보존한다.

### 3.3 보편 사면체 정리와 오중 동치 정리 (`TetrahedronMap.lean`)

- **정리 10 (`Phi_bijective`, `Psi_bijective`, `Phi_nondegenerate`, `Psi_nondegenerate`)**: $\Phi$와 $\Psi$는 모든 양측 스큐 브레이스에서 명시적 역공식을 갖는 전단사이며, 모든 테트라헤드랄 스큐 브레이스에서 3개 좌표 모두 비퇴화이다. 특히 $\Phi$의 둘째 좌표 역공식은 $s := \ominus(x \star (z^{-1_\circ} \circ v))$에 대해
  $$y = \mathrm{bconj}_{\ominus x}\big(v \circ s^{-1_\circ}\big)$$
  로 닫힌 형태를 갖는다.
- **정리 11 (`rGV_satisfies_YBE_of_TE`, `rGV_satisfies_YBE`)**: $\Phi$가 3차원 사면체 방정식을 만족하면 $z = 0$ 절편 $r_{\mathrm{GV}}$가 2차원 양–백스터 방정식을 만족한다.
- **정리 12 (`Phi_satisfies_TE`, `Psi_satisfies_TE`, `UpperTri_Phi_satisfies_TE`)**: 임의의 테트라헤드랄 스큐 브레이스 $B$에서 $\Phi$와 $\Psi$는 자몰로치코프 사면체 방정식을 만족한다. 증명은 환·행렬·몫군(quotient)을 쓰지 않고 6성분 비가환 군 $\mathcal{G}_4(B)$의 단사 6중곱 $\Pi_{\mathrm{fwd}} : B^6 \hookrightarrow \mathcal{G}_4(B)$과 모서리 켤레 작용 $\mathrm{Conj}_c(s_1)$을 통해
  $$\Pi_{\mathrm{rev}}(s) = \mathrm{Conj}_c(\ominus s_1)\big(\Pi_{\mathrm{fwd}}(\mathrm{LHS}(s))\big) = \mathrm{Conj}_c(\ominus s_1)\big(\Pi_{\mathrm{fwd}}(\mathrm{RHS}(s))\big)$$
  를 유도하는 순수 군론적 논증이다. $\Psi$는 $\mathrm{Opp}(B)$ 쌍대성으로 즉시 도출되며, 탑 $\mathcal{G}_n(B)$에 적용해 임의의 계수 $n \in \mathbb{N}$의 고차원 해 $\Phi_{\mathcal{G}_n(B)}$를 얻는다.
- **정리 13 (`five_way_equivalence`)**: 임의의 양측 스큐 브레이스 $B$에 대해 다음 조건은 모두 동치이다.
  1. $\forall a, b, c \in B,\; \lambda_a(\mu_c(b)) = \mu_c(\lambda_a(b))$
  2. $\forall a, c, x \in B,\; (a \star c) \boxplus x = x \boxplus (a \star c)$
  3. $\mathcal{G}_3(B)$의 곱 $\bullet$이 결합법칙을 만족함
  4. $\Phi$가 자몰로치코프 사면체 방정식을 만족함
  5. $\Psi$가 자몰로치코프 사면체 방정식을 만족함

### 3.4 2단계 멱영 $\mathbb{Z}^2$-족 $\Theta_{k,m} = \Phi^k \circ \Psi^m$ (`TwoStepFamily.lean`)

`TwoStepTetrahedralSkewBrace B`는 테트라헤드랄 스큐 브레이스 중 모든 덧셈 교환자가 중심에 속하고($[B, B]_+ \subseteq Z(B, \boxplus)$) 삼중 스타 곱이 소멸하는($(a \star b) \star c = 0$) 클래스이다.

- **정리 14 (`Phi_twoStep`, `Psi_twoStep`, `Phi_Psi_comm`)**: 모든 2단계 테트라헤드랄 스큐 브레이스에서 $\Phi$와 $\Psi$는 중심-소멸자 결함항을 통한 닫힌 덧셈 형태를 가지며 $\Phi \circ \Psi = \Psi \circ \Phi$로 가환한다.
- **정리 15 (`Theta_comp`, `Theta_eq_iter`, `Theta_bijective`, `Theta_nondegenerate`, `Theta_satisfies_TE`)**: 모든 $(k, m) \in \mathbb{Z}^2$에 대해 $\Theta_{k,m} = \Phi^k \circ \Psi^m$는 군 작용 법칙 $\Theta_{k_2,m_2} \circ \Theta_{k_1,m_1} = \Theta_{k_1+k_2, m_1+m_2}$를 만족하는 전단사·3좌표 비퇴화 사상이며, **모든 $(k, m) \in \mathbb{Z}^2$에 대해 자몰로치코프 사면체 방정식을 만족한다.**

### 3.5 보편 비가환 족과 구체적 분리 모형 (`Models.lean`)

임의의 군 $G$, 임의의 결합 제이콥슨 근기환(Jacobson radical ring) $R$, 임의의 군 준동형 $f : G \to (R, +)$에 대해 $B(G, R, f) := G \times R$ 위에
$$(g_1, r_1) \boxplus (g_2, r_2) := (g_1 g_2,\; r_1 + r_2), \qquad (g_1, r_1) \circ (g_2, r_2) := \big(g_1 g_2,\; r_1 + r_2 + (r_1 + f(g_1))(r_2 + f(g_2))\big)$$
를 부여한 `SemiRadicalBrace G R f`가 테트라헤드랄 스큐 브레이스임을 전칭 증명한다(`SemiRadicalBrace.instTetrahedralSkewBrace`). 이를 바탕으로 네 가지 경계 증인을 형식 증명했다.

| 모형 | Lean 정리 | 구조적 성질 | 증명된 결론 |
|---|---|---|---|
| `S3Opp` ($S_3^{\mathrm{op}}$, 위수 6) | `S3Opp_not_star_central`, `S3Opp_Phi_not_TE`, `S3Opp_not_bimodule_assoc` | 비가환 양측 스큐 브레이스 | 중심성·$\mathcal{G}_3$ 결합법칙·$\Phi$/$\Psi$ 사면체 방정식 모두 실패 ($\mathrm{Tetrahedral} \subsetneq \mathrm{TwoSided}$) |
| `ModelH3U4` ($H_3(\mathbb{Z}) \times U_4(\mathbb{Z})$) | `ModelH3U4_properties` | 무한, 특성 0, $\boxplus$·$\circ$ 모두 비가환, 3단계 $(a \star b) \star c \neq 0$ | $\Phi, \Psi$가 TE 충족, 전단사·3좌표 비퇴화, 비대합($\Phi^2 \neq \mathrm{id}$) |
| `ModelH3U3` ($H_3(\mathbb{Z}) \times U_3(\mathbb{Z})$) | `ModelH3U3_Z2_threeWayMixing_and_faithful` | 무한, 특성 0, 비가환 2단계 테트라헤드랄 브레이스 | 모든 $k \neq 0, m \neq 0$에 대해 $\Theta_{k,m}$이 **3좌표 동시 이동**($u \neq x, v \neq y, w \neq z$), TE 충족, $\mathbb{Z}^2$-작용 충실($\Theta_{k_1,m_1} = \Theta_{k_2,m_2} \Rightarrow k_1=k_2 \wedge m_1=m_2$) |
| `ModelS3Poly` ($S_3 \times t\mathbb{F}_2[t]/(t^4)$, 위수 48) | `ModelS3Poly_properties` | 비멱영·무중심 인자 $S_3$, $(a \star b) \star c \neq 0$ | 비멱영 덧셈군에서도 $\Phi$가 TE 충족, 비대합($\Phi^2 \neq \mathrm{id}$) |

### 3.6 비가환 사면체 바이크완들, 보편 3-코사이클, 4차원 2-브레이드 상태합 불변량 (`SurfaceInvariants.lean`)

- **정리 16 (`tetraBiquandle_iff_bicommuting`, `six_way_equivalence`)**: 2-매듭/표면-매듭 색칠 대수인 사면체 바이크완들 공리(삼중점 사상 $\Phi$와 4중점 자몰로치코프 호환성)가 오중 동치 정리의 다섯 조건과 정확히 동치임을 증명하여 **육중 동치 정리**로 확장한다.
- **정리 17 (`deadInvariant_isTetrahedronCocycle`, `tripleStar_isTetrahedronCocycle_Phi`)**:
  1. 임의의 2단계 테트라헤드랄 스큐 브레이스 $B$와 가환군 $A$에 대해, `IsDead` 이동에 불변인 모든 3-코체인 $\omega : B^3 \to A$는 모든 $(k, m) \in \mathbb{Z}^2$에 대해 $\Theta_{k,m}$의 정확한 사면체 3-코사이클 방정식($\mathrm{teWeightLHS} = \mathrm{teWeightRHS}$)을 만족한다.
  2. 3단계 멱영 테트라헤드랄 브레이스($(a \star b) \star c \in Z(B, \boxplus)$, 4중 스타 곱 소멸)에서는 $\omega_{\star 3}(x, y, z) := (x \star y) \star z$가 $\Phi$의 보편 사면체 3-코사이클을 이룬다.
- **정리 18 (`evalMovie_zamolodchikov`, `evalMovie_local_invariant`, `surfaceStateSum_conj`, `surfaceStateSum_invariant`)**: 길이 $L$의 닫힌 브레이드 위의 4차원 2-브레이드 무비(`Movie L`, 원소: 양/음 삼중점 `r3`/`r3inv`, 원거리 교환 `swap`, 순환 이동 `rot`)에 대해, 자몰로치코프 4중점 변형(`zamPathA ↔ zamPathB`), 삼중점 상쇄(`r3; r3inv ↔ []`), 원거리 가환성, 순환 이동 결합, 그리고 임의의 무비 켤레(`M' ++ M ++ M'⁻¹`)로 생성되는 닫힌 곡면 동치 `ClosedMovieEquiv` 아래에서 가중 상태합
  $$\mathcal{I}_{T,\omega}(M)(a) := \big|\{\, s \in B^L \mid \mathrm{evalMovie}_1(M, s) = s \;\wedge\; \mathrm{evalMovie}_2(M, s) = a \,\}\big|$$
  이 정확히 불변임을 증명한다.
- **정리 19 (`nonInvertible_of_stateSum_ne`, `surfaceStateSum_noTriplePoints_zero`, `triplePoint_obstruction_of_nonzero_weight`)**:
  1. 어떤 $a \in A$에 대해 $\mathcal{I}(M)(a) \neq \mathcal{I}(M^{-1})(a)$이면 $M$은 방향 반전 $M^{-1}$과 4차원 동치가 아니다(엄밀한 4D 비가역성).
  2. 삼중점이 0개인 모든 무비 $M'$은 $a \neq 0$에 대해 $\mathcal{I}(M')(a) = 0$이므로, $\mathcal{I}(M)(a) \neq 0$인 $a \neq 0$가 존재하면 $M$은 삼중점 0개의 4차원 2-브레이드 곡면으로 변형될 수 없다(삼중점 장애 정리).

### 3.7 4차원 매듭 2-토러스 비가역성·삼중점 장애 및 비가환 3좌표 혼합 시너지 (`SurfaceWitnesses.lean`)

위수 27의 비가환 2단계 테트라헤드랄 스큐 브레이스 $H_3(\mathbb{F}_3)$($\boxplus$는 하이젠베르크 군, $x \star y = (0, 0, (x_a + x_b) y_a)$는 비가환 스타 곱, `H3F3.nonabelian_and_noncommStar`)와 동일한 $\star$-곱을 공유하는 가환 쌍둥이 $\mathrm{Ab}(\mathbb{F}_3)$, 그리고 보편 사면체 3-코사이클 $\omega_{\mathrm{mix}}(x, y, z) := (x \star z)_c + (x \star y)_c^2 \in \mathbb{F}_3$ (`H3F3.omegaMix_isTetrahedronCocycle`)을 구성한다.

Dead-좌표($c$-성분)에 대한 아핀 전파(`evalMovie_affine_H3`)와 정확한 곱 인수분해(`card_filter_eq_mul_reduced`)를 통해 $27^7 = 10{,}460{,}353{,}203$개 및 $27^6 = 387{,}420{,}489$개 상태 공간을 단 **729개** 대표 원소로 무손실 환원하고, 깊이 6 트리 합산(`sumAB3E`)으로 `native_decide` 없이 순수 Lean 4 커널 `rfl`로 모든 상태합을 확정한다.

| 4D 매듭 곡면 / 정리 | 상태 공간 | 브레이스·연산자 | 커널 검증 상태합 다항식 $\mathcal{I}(M) = \sum_{a \in \mathbb{F}_3} c_a t^a$ | 증명된 4차원 위상 결론 |
|---|---|---|---|---|
| `movieCinquefoil` ($5_1$ 오엽 매듭 2-토러스, $L=7$, 삼중점 4개) | $27^7 = 10{,}460{,}353{,}203$ | $H_3(\mathbb{F}_3),\; \Theta_{1,1}$ | $M$: $2727 + 216 t + 1188 t^2$<br>$M^{-1}$: $2727 + 1188 t + 216 t^2$ | **`cinquefoilTorus_nonInvertible`**: 4D 방향 반전 비가역 ($216 \neq 1188$)<br>**`cinquefoilTorus_triplePoint_obstruction`**: 삼중점 0개 곡면으로 변형 불가 |
| `movieM6` vs `movieM6⁻¹` vs `movieM6Triv` ($W_6 = \Delta_3^2$, $L=6$, 삼중점 2개) | $27^6 = 387{,}420{,}489$ | $H_3(\mathbb{F}_3),\; \Theta_{1,1}$ | `movieM6`: $2727 + 1188 t + 216 t^2$<br>`movieM6⁻¹`: $2727 + 216 t + 1188 t^2$<br>`movieM6Triv`: $c_1 = c_2 = 0$ | **`torusLinkM6_nonInvertible`**, **`torusLinkM6_ne_triv`**, **`torusLinkM6_triplePoint_obstruction`** |
| **비가환 + 3좌표 혼합 시너지** (`nonAbelian_threeWayMixing_separation`) | $27^6 = 387{,}420{,}489$ (`movieM6`) | $\Phi = \Theta_{1,0}$ vs $\Theta_{1,1} = \Phi \circ \Psi$ | $\Phi$ 단독: $H_3(\mathbb{F}_3)$과 $\mathrm{Ab}(\mathbb{F}_3)$ **완전 일치** ($4239 + 2538 t + 1242 t^2$, 총 8019)<br>$\Theta_{1,1}$: $\mathrm{Ab}(\mathbb{F}_3)$는 총 8019 유지 ($4077 + 2376 t + 1566 t^2$), $H_3(\mathbb{F}_3)$는 **4131로 급감** ($2727 + 1188 t + 216 t^2$) | 단일 $\Phi$만으로는 가환/비가환 브레이스의 4D 불변량이 동일하지만, **3좌표 혼합 $\Theta_{1,1}$과 비가환성($H_3(\mathbb{F}_3)$)이 결합될 때 비로소 고유한 비가환 4D 위상 신호가 발현됨** |

---

## 4. 선행 연구와의 비교

| 선행 연구 | 다루는 대상과 결과 | 본 연구의 관계 및 추가 결과 |
|---|---|---|
| W. Rump (2007) | 가환 덧셈군의 브레이스 $\leftrightarrow$ 근기환, 2D 대합 양–백스터 해 | 본 연구는 비가환 $(B, \boxplus)$를 포함하며 3D 사면체 방정식으로 확장한다. |
| L. Guarnieri & L. Vendramin (2017) | 스큐 브레이스 $\leftrightarrow$ 2D 비대합·비퇴화 양–백스터 해 $r_{\mathrm{GV}}$ | 본 연구의 $\Phi(x, y, 0) = (r_{\mathrm{GV}}(x, y), 0)$가 $r_{\mathrm{GV}}$를 3D로 비자명하게 변형하며, $z=0$에서 정확히 환원된다. |
| T. Nasybullov (2019), A. Sciandra (2025/2026) | 양측 스큐 브레이스의 군 구조와 $\star$-곱 결합법칙·중심성 $A \star A \subseteq Z(A, +)$ | 본 연구는 $A \star A \subseteq Z(A, +)$가 (i) $\lambda_a \circ \mu_c = \mu_c \circ \lambda_a$, (ii) 비가환 상삼각 브레이스 탑 $\mathcal{G}_n(B)$ 존재성, (iii) $\Phi, \Psi$의 자몰로치코프 사면체 방정식 충족과 **정확히 동치**임을 증명한다. |
| R. Kashaev, I. Korepanov, S. Sergeev (1998); A. Doliwa & R. Kashaev (2020); S. Igonin & S. Konstantinou-Rizos (2022–2023) | 환·대수 위의 행렬 재인수분해 Lax 표현과 유리(birational) 사면체 사상 | 선행 연구는 환·행렬(또는 분모 특이점을 갖는 유리 사상)에 의존한다. 본 연구는 **환 구조와 행렬이 존재하지 않는 비가환 군 $(B, \boxplus)$** 위에서 특이점 없는 집합론적 해와 행렬-독립 상삼각 탑 $\mathcal{G}_n(B)$를 구성하고, $\mathcal{G}_4(B)$의 모서리 켤레 작용 $\mathrm{Conj}_c$으로 비가환 사면체 방정식을 직접 증명한다. |
| V. Bardakov et al. (2022); I. Colazzo, E. Jespers et al. (2024) | 군 단어/삼항 대수 기반 심플렉스 해, 스큐 브레이스의 오각형(pentagon) 방정식 해 | 오각형 방정식($S_{23}S_{13}S_{12} = S_{12}S_{23}$)이 아니라 자몰로치코프 사면체 방정식($3$-심플렉스 방정식)에 대한 스큐 브레이스의 직접적 필요충분 특성화와 2단계 $\mathbb{Z}^2$-족을 확립한다. |

---

## 5. 기계 검증 범위와 공리 감사

검증 명령:

```sh
bash scripts/verify.sh
```

- **형식화 규모**: 순수 Lean 4.16.0 코어 19개 핵심 모듈(4개 기둥 패키지 + 4개 진입점 + 루트 + 감사 스크립트 5종), 총 26,037줄, 공개 정리 874개(보조 `private theorem` 456개 포함 총 1,330개 정리), 구성적 인스턴스 25개.
- **감사 결과 (`Audit.lean`, 332개 핵심 정리)**: 모든 정리가 표준 공리 `[]`, `[propext]`, `[Quot.sound]`, `[propext, Quot.sound]`만 사용한다. `sorryAx`, 사용자 정의 `axiom`, `Lean.ofReduceBool`(`native_decide`), `Classical.choice`는 0개이다.
- **계산 탐색 기록과 증명의 구분**: Lean 형식화에 앞서 소규모 비가환 양측 스큐 브레이스($S_3, D_4, Q_8, A_4, D_6$ 총 82개) 및 $t\mathbb{Q}[t]/(t^m)$, $2\mathbb{Z}/2^m\mathbb{Z}$, $U_n(\mathbb{F}_p)$ 위의 유한 탐색을 통해 후보 가설을 검정했다. 특히 $\Phi^2$의 사면체 방정식 오차가 $t\mathbb{Q}[t]/(t^5)$까지 소멸하고 $t\mathbb{Q}[t]/(t^6)$에서 처음 나타난다는 반례와, $\Phi \circ \Psi$의 오차가 $t\mathbb{Q}[t]/(t^4)$ 및 비멱영 $S_4 \times t\mathbb{F}_2[t]/(t^3)$에서 나타난다는 반례를 유한 계산으로 확인한 뒤, 정확한 전칭 성립 조건(`TetrahedralSkewBrace` 및 `TwoStepTetrahedralSkewBrace`)을 분리하여 Lean 4에서 전칭 증명했다.

---

## 6. 미해결 문제 (Open Problems)

1. **비멱영(임의 계수) 비가환 브레이스 위의 3좌표 동시 이동 해**: 2단계 조건($(a \star b) \star c = 0$, $[B, B]_+ \subseteq Z(B, \boxplus)$) 없이, 임의의 테트라헤드랄 스큐 브레이스 $B$ 위에서 특이점 없이 세 좌표를 모두 비자명하게 이동시키는 자연스러운 사면체 해(또는 쌍-브레이스 구조)가 존재하는가?
2. **차수 4($R^5 = 0$) 거듭제곱 현상의 정확한 대수적 기원**: 유한 계산에서 $\Phi^k$($k \in \mathbb{Z}$)의 사면체 방정식 오차는 $R^5 = 0$인 모든 검정 근기환($t\mathbb{Q}[t]/(t^5)$, $U_5(\mathbb{F}_3)$, $U_5(\mathbb{Q})$)에서 항등적으로 소멸하고 $R^6 = 0$($t\mathbb{Q}[t]/(t^6)$)에서 처음 나타난다. 4단계 멱영 근기환(또는 4단계 테트라헤드랄 스큐 브레이스)에서 $\forall k \in \mathbb{Z},\; \mathrm{TE}(\Phi^k)$가 보편 정리로 성립하는지 여부와 그 차수-5 장애 다항식의 정확한 구조는 미해결이다.
3. **고차원 $n$-심플렉스($n \ge 4$) 브레이스 구조**: 2-심플렉스(양–백스터)의 스큐 브레이스와 3-심플렉스(사면체)의 테트라헤드랄 스큐 브레이스에 대응하여, 자명한 좌표 고정 리프팅을 제외한 진정한 4-심플렉스 이상의 스큐-브레이스 해를 지배하는 대수 구조의 특성화는 미해결이다.
4. **구조 2-군(Structure 2-Group)과 분류**: Guarnieri–Vendramin이 2D 비퇴화 해로부터 구조군과 유도 스큐 브레이스를 복원한 것처럼, 임의의 비퇴화 3D 사면체 해로부터 테트라헤드랄 스큐 브레이스(또는 교차 가군/2-브레이스)를 복원하는 역함자 이론은 미해결이다.

