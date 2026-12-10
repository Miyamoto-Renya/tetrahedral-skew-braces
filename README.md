# Tetrahedral Skew Braces

순수 **Lean 4.16.0 코어** (Mathlib 미사용 · `sorry` 0개 · 사용자 정의 공리 0개 · `Classical.choice` 0개 · `native_decide` 0개 · 컴파일러 경고 0개)로 구축한 **4대 수학적 기둥**의 독립 형식 증명 저장소입니다.

## 한눈에 보는 구성 및 검증 규모

| 기둥 (Pillar) | 디렉토리 | 핵심 주제 | 모듈 | 줄 수 | 공개 / 전체 정리 | 인스턴스 | 감사 정리 | 이론 문서 |
|---|---|---|---:|---:|---:|---:|---:|---|
| **1. Braces** | `TetrahedralSkewBraces/Braces/` | 비가환 테트라헤드랄 스큐 브레이스, 행렬-독립 상삼각 탑 $\mathcal{G}_n(B)$, 자몰로치코프 사면체 방정식 $\Phi, \Psi, \Theta_{k,m}$ | 5 | 4,666 | 270 / 301 | 15 | 53 | [01-braces-and-4d-topology.md](docs/01-braces-and-4d-topology.md) |
| **2. Topology4D** | `TetrahedralSkewBraces/Topology4D/` | 비가환 사면체 바이크완들(육중 동치), 보편 3-코사이클, $H_3(\mathbb{F}_3)$ 오엽 매듭 2-토러스 4D 비가역성 · 삼중점 장애 | 2 | 4,823 | 115 / 328 | 7 | 21 | [01-braces-and-4d-topology.md](docs/01-braces-and-4d-topology.md) |
| **3. SpinorNOF** | `TetrahedralSkewBraces/SpinorNOF/` | 3+1D 보손–스피너 초-대수, 비선형 DAG 홀수-스핀 등뼈, $Q_4$ 대 $A_5$ 전칭 $\forall k \ge 2$ Gowers-$U^k$ 상전이, 비-코시–슈바르츠 구멍-장애 · $+k$-증폭 · 전역 $\ell_k$-평균 · 비유계 $\ell_0$-희소성 | 8 | 10,876 | 386 / 507 | 3 | 158 | [02-spinor-nof-and-non-cs.md](docs/02-spinor-nof-and-non-cs.md) |
| **4. Rule30** | `TetrahedralSkewBraces/Rule30/` | Wolfram Rule 30 우/좌 대각선 주기성 · 전칭 $\forall k \ge 2$ NOF 지수 경계, 영-벽/일-벽 9-스텝 쌍대 결정화, `011`·`0^{10}1` 반-진공, 양의 엔트로피 무한 정규언어 2종 & 주기-8 양극단 제거, 1D/비가환 No-Go 대 최초의 비자명 $3 \times 3$ Arctic 행렬 증인, **주기-2 `01` 우측 반평면 $\Sigma_{\mathrm{right}}$ 고차 금지어 계층 · 임의-폭 희소 해밍 무게($w \le 8$) 및 임의-폭·임의-무게 유계 변동($k \le 10$ 비트 반전) 무조건 제거** | 5 | 7,420 | 148 / 268 | 0 | 145 | [03-rule30-aperiodicity.md](docs/03-rule30-aperiodicity.md) |
| **합계** | **4개 기둥 + 진입점 5개** | **100% 커널 검증 완료** | **20** | **27,785** | **919 / 1,404** | **25** | **377** | [ARCHITECTURE.md](docs/ARCHITECTURE.md) |

## 빠른 빌드 및 원클릭 검증

```sh
# 전체 빌드 + 경고 검사 + 전체/기둥별 커널 공리 감사 + 메트릭 집계
bash scripts/verify.sh
```

원하는 기둥만 단독으로 빌드하거나 감사할 수도 있습니다.

```sh
lake build TetrahedralSkewBraces.Rule30
lake env lean audit/AuditRule30.lean
```

## 모듈 목록

### Pillar 1 — `Braces/` (3D 자몰로치코프 사면체 방정식 & 비가환 스큐 브레이스)
- `Braces/Basic.lean`: 양측·테트라헤드랄 스큐 브레이스, 보편 켤레-교환자 항등식(`lam_mu_eq_conj`), 가환성-중심성 동치(`bicommuting_iff_star_central`), 교환자 소멸 정리, 반대-브레이스 쌍대성(`Opp B`).
- `Braces/UpperTriangularTower.lean`: 이중가군 브레이스 $\mathcal{G}_3(B)$ 결합법칙 동치, 3체 비가환 Lax 인수분해(`lax3_exact_factorization`), 임의 $n \in \mathbb{N}$ 행렬-독립 상삼각 탑 $\mathcal{G}_n(B)$, 구성적 역원, 자기함자성.
- `Braces/TetrahedronMap.lean`: 사면체 브레이스 사상 $\Phi, \Psi$, 전단사·3좌표 비퇴화성, 3D $\to$ 2D 양–백스터 환원(`rGV_satisfies_YBE`), $\mathcal{G}_4(B)$ 모서리 켤레 작용을 통한 보편 사면체 정리(`Phi_satisfies_TE`, `Psi_satisfies_TE`), 오중 동치 정리.
- `Braces/TwoStepFamily.lean`: 2단계 멱영 테트라헤드랄 스큐 브레이스 위의 $\Phi \circ \Psi = \Psi \circ \Phi$ 및 전칭 $(k, m) \in \mathbb{Z}^2$ 사면체 해 족 $\Theta_{k,m} = \Phi^k \circ \Psi^m$.
- `Braces/Models.lean`: 보편 비가환 족 `SemiRadicalBrace G R f`와 4대 경계 증인(`S3Opp`, `ModelH3U4`, `ModelH3U3`, `ModelS3Poly`).

### Pillar 2 — `Topology4D/` (4차원 매듭 곡면 상태합 불변량)
- `Topology4D/SurfaceInvariants.lean`: 비가환 사면체 바이크완들과 **육중 동치 정리**(`six_way_equivalence`), 보편 3-코사이클 정리, 4D 2-브레이드 무비 동치 상태합 불변성(`surfaceStateSum_invariant`), 방향 반전 비가역성 및 삼중점 장애 정리.
- `Topology4D/SurfaceWitnesses.lean`: 위수 27 하이젠베르크 브레이스 $H_3(\mathbb{F}_3)$ 대 가환 쌍둥이 $\mathrm{Ab}(\mathbb{F}_3)$, Dead-좌표 무손실 인수분해($27^7 \to 729$), 오엽 매듭($5_1$) 2-토러스 4D 비가역성 · 삼중점 장애(`cinquefoilTorus_nonInvertible`, `cinquefoilTorus_triplePoint_obstruction`), 비가환성 + 3좌표 혼합 시너지 분리(`nonAbelian_threeWayMixing_separation`).

### Pillar 3 — `SpinorNOF/` (3+1D 스피너 초-대수, 고차 NOF & 비-코시–슈바르츠 이론)
- `SpinorNOF/SuperAlgebra.lean`: 스피너 3-코사이클, 보편 3+1D 경계 이상 법칙(`openMovie_boundary_anomaly`), $\mathbb{Z}/2$-등급 보손–스피너 초-대수, 비선형 증명 DAG 홀수-스핀 등뼈 장애(`dag_odd_spin_backbone`), 순수 `Int` 3체 Gowers-$U^3$ 코시–슈바르츠 및 3자 NOF 지수 하한.
- `SpinorNOF/A5Witnesses.lean`: $\mathrm{SL}(2, 5) \to A_5$ 순수 대수 구성, $C_{15}$ 전원 $Q_8$-장애, 전칭 $\forall m$ 클라인-4 장애 공식 $4O(m) = 3(3^m - (-1)^m)$, 고전 불 보간 불가 + 4D 3중 직교성, 보로메안 스피너 UNSAT, 가해 $Q_4$ 대 비가해 $A_5$ 3자 NOF 상전이.
- `SpinorNOF/HigherNOF.lean` & `SpinorNOF/HigherA5Witnesses.lean`: 보편 $\forall k \ge 1, \forall n \in \mathbb{N}$ NOF · 순수 정수 Gowers-$U^k$ 이론, 4D 브레이드 스왑/스위프 리프팅, 전칭 $\forall k \ge 2$ $Q_4$ 붕괴 대 $A_5$ 지수 하한 상전이.
- `SpinorNOF/GaugeNOF.lean` & `SpinorNOF/A5NonCSWitnesses.lean`: 코시–슈바르츠 없는 4D 스피너-게이지 구멍-장애 · 홀짝 잠금, 비유계 게이지-NOF 합 & 비선형 `GaugeNOFDAG` 전칭 불가능성, 임의 비대칭 분해 $+k$-지수 증폭 $4(2M)^k \le W(D)\,\delta^k$ (50% 결함 시 $4 \cdot 2^k \le W(D)$), 가환군 대 $A_5$ 구조 분리.
- `SpinorNOF/AverageNOF.lean` & `SpinorNOF/A5AverageWitnesses.lean`: 순수 `Nat` $k$-변수 AM–GM, 무대칭 레이놀즈-스피너 소멸, 점별 가정 없는 전역 $\ell_k$-평균 $+k$-증폭, **비유계 진폭·무제한 가중치 $\ell_0$-희소성 지수 랭크 하한 $3^{k-1} + (-1)^k \le 4Rs$**, $A_5$ 다중-궤도 전 궤도 동시 DAG 소멸.

### Pillar 4 — `Rule30/` (Wolfram Rule 30 경계, 단일-열 비주기성 & Arctic 행렬 이론)
- `Rule30/Core.lean`: `findTrueUpto`, `list_all_bool_spec`, `isOddNat`, 주기-8 위상 시계 `ph8OfNat` 등 공통 구성적 코어.
- `Rule30/Boundary.lean`: 단일-`1` Rule 30의 **모든** 우측 대각선 2-거듭제곱 주기성($O(1)$ 지름길), 좌측 반평면 시공간 쌍대성, 전사성 대 비단사성, 최좌측 선형 분리 및 $t=1$ 붕괴 대 전칭 $\forall k \ge 2$ NOF / Gowers-$U^k$ 지수 하한 및 Rule 90 상전이.
- `Rule30/Aperiodicity.lean`: 보편 인접 2열(서로 다른 주기) 불가능성, 주기-1 무조건 제거, 9-스텝 영-벽 결정화 및 임의-폭 성장, `011` 반-진공 & 임의 $2^m$개 단어 $0^k u 011$ 지수 제거, 주기-8 `00000011` 사건의 지평선 제거, 주기-2 자율 영-벽 디커플링 · 6열 $\mathbb{F}_2$-선형 붕괴, $0^k 11$ 위상 잠금, 비가환 너비-2 보존 법칙 No-Go.
- `Rule30/Arctic.lean`: 비소거 Arctic(Max-Plus) 반환 & 보편 스펙트럼 수축, 시딩 없는 너비-5 9-스텝 일-벽 결정화 & 쌍대 성장, `011` 없는 $1^k u$ 지수 제거, **양의 엔트로피 무한 정규언어 2종**(모든 `1`-런 $\ge 9$ 전체; `0^{10}1` 반-진공을 통한 모든 `0`-런 $\ge 16$ · No-`11` / `{1,2,≥9}` 전체), 주기-8 `01111111` 사건의 지평선 제거, 1D Arctic No-Go 대 **최초의 비자명 전-유한 $3 \times 3$ Arctic 행렬 증인**, 모든 $d \in \mathbb{N}$ 좌측 대각선 삼각 리셋 궁극 주기성.
- `Rule30/Period2Frontier.lean`: 주기-2 `01`의 우측 반평면 $\Sigma_{\mathrm{right}}$ 고차 금지어 계층(`01001` 4-열 유일 결정 잠금, `101001` · `0100101` · `010010001` 무조건 제거), `evalZeroWall` 광원뿔 인과율 및 $O(t)$ 증분 2-대각선 커널 검증기, **Dimitrov–Howe(2025)식 임의-폭 $N \in \mathbb{N}$ 해밍 무게 $w \le 8$ 무조건 제거**, 그리고 **`1^∞ → 0^∞` 붕괴 + 접미사 반전 귀납법을 통한 임의-폭 $N \in \mathbb{N}$·임의-무게 $w \in \mathbb{N}$ 유계 변동($k \le 10$ 비트 반전, 최대 5개 임의 길이 `1`-블록) 무조건 제거**.

## 문서 및 감사 로그

- [아키텍처 및 검증 가이드](docs/ARCHITECTURE.md)
- [이론 문서 1: 테트라헤드랄 스큐 브레이스 & 4D 매듭 곡면](docs/01-braces-and-4d-topology.md)
- [이론 문서 2: 3+1D 스피너 초-대수, 고차 NOF & 비-코시–슈바르츠 이론](docs/02-spinor-nof-and-non-cs.md)
- [이론 문서 3: Wolfram Rule 30 경계, 단일-열 비주기성 & Arctic 행렬 이론](docs/03-rule30-aperiodicity.md)
- [커널 공리 감사 로그](audit/audit.log) (377 / 377 CLEAN)
