# Architecture & Verification Guide

본 저장소는 Mathlib을 전혀 사용하지 않는 **순수 Lean 4.16.0 코어** 형식화 프로젝트로, 20개 핵심 모듈을 **4개의 독립 수학적 기둥(Pillar)**과 4개의 기둥별 진입점(barrel) 모듈로 계층화하여 관리합니다.

## 1. 모듈 의존성 그래프 (DAG)

```mermaid
flowchart TD
  subgraph P1["Pillar 1: Braces (3D Tetrahedron Equation)"]
    B1[Braces.Basic] --> B2[Braces.UpperTriangularTower]
    B1 --> B3[Braces.TetrahedronMap]
    B2 --> B3
    B1 --> B4[Braces.TwoStepFamily]
    B2 --> B4
    B3 --> B4
    B1 --> B5[Braces.Models]
    B2 --> B5
    B3 --> B5
    B4 --> B5
  end

  subgraph P2["Pillar 2: Topology4D (4D Knotted Surfaces)"]
    T1[Topology4D.SurfaceInvariants] --> T2[Topology4D.SurfaceWitnesses]
  end

  B1 --> T1
  B2 --> T1
  B3 --> T1
  B4 --> T1

  subgraph P3["Pillar 3: SpinorNOF (4D Spinor & Non-CS NOF)"]
    S1[SpinorNOF.SuperAlgebra] --> S2[SpinorNOF.A5Witnesses]
    S1 --> S3[SpinorNOF.HigherNOF]
    S2 --> S4[SpinorNOF.HigherA5Witnesses]
    S3 --> S4
    S1 --> S5[SpinorNOF.GaugeNOF]
    S3 --> S5
    S2 --> S6[SpinorNOF.A5NonCSWitnesses]
    S5 --> S6
    S5 --> S7[SpinorNOF.AverageNOF]
    S6 --> S8[SpinorNOF.A5AverageWitnesses]
    S7 --> S8
  end

  T1 --> S1

  subgraph P4["Pillar 4: Rule30 (Irreducibility & Aperiodicity)"]
    R0[Rule30.Core] --> R2[Rule30.Aperiodicity]
    R1[Rule30.Boundary] --> R2
    R2 --> R3[Rule30.Arctic]
    R0 --> R4[Rule30.Period2Frontier]
    R1 --> R4
    R2 --> R4
  end

  S3 --> R1
```

## 2. 기둥별 단독 빌드 및 감사 명령

원하는 기둥만 독립적으로 빌드하고 감사할 수 있습니다.

| 기둥 | 단독 빌드 | 단독 커널 공리 감사 |
|---|---|---|
| 전체 저장소 | `lake build` | `lake env lean Audit.lean` |
| Pillar 1 (`Braces`) | `lake build TetrahedralSkewBraces.Braces` | `lake env lean audit/AuditBraces.lean` |
| Pillar 2 (`Topology4D`) | `lake build TetrahedralSkewBraces.Topology4D` | `lake env lean audit/AuditTopology4D.lean` |
| Pillar 3 (`SpinorNOF`) | `lake build TetrahedralSkewBraces.SpinorNOF` | `lake env lean audit/AuditSpinorNOF.lean` |
| Pillar 4 (`Rule30`) | `lake build TetrahedralSkewBraces.Rule30` | `lake env lean audit/AuditRule30.lean` |

전체 빌드 + 경고 검사 + 5종 감사 + 자동 메트릭 집계를 한 번에 실행하려면:

```sh
bash scripts/verify.sh
```

## 3. 엄격한 제로-공리(Zero-Axiom) 규율

본 프로젝트의 모든 정리는 다음 기준을 강제하며, `scripts/verify.sh` 및 GitHub Actions CI에서 자동 검증됩니다.

1. **Mathlib 미사용**: `lakefile.toml`에 외부 의존성이 0개입니다.
2. **금지 공리 0개**: `sorryAx`, 사용자 정의 `axiom`, `Classical.choice`, `Lean.ofReduceBool`(`native_decide`) 사용을 전면 금지합니다.
3. **허용 표준 공리**: 오직 Lean 4 커널 기본 공리 `[]`, `[propext]`, `[Quot.sound]`, `[propext, Quot.sound]`만 허용합니다.
4. **컴파일러 경고 0개**: 미사용 변수, `linter` 경고 등을 일절 허용하지 않습니다.
