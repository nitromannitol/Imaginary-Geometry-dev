import IGBlueprint.Lib.N4_6Future

/-! A restarted generating path maps to the actual future curve of the
original stage, even when both have a finite killing time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6FutureMap

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6Future
open IGBlueprint.Lib.N4_6Zip IGBlueprint.Lib.N4_6PathTip
open IGBlueprint.Lib.PathMeasurable

/-- The terminal values of the two stages agree through the zipping chart. -/
theorem endpoint_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hl : b.life = a.life - t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t) :
    a.zipChart t b.endPoint = a.endPoint := by
  by_cases htop : a.life = ⊤
  · have hbtop : b.life = ⊤ := by rw [hl,htop,ENNReal.top_sub_coe]
    obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,-⟩ := exists_global_prefix ha hWa ha0 htL
    rw [Stage.endPoint,Stage.endPoint,if_pos hbtop,if_pos htop]
    exact (zipChart_of_global ht hγ hV hV0 hr hVE).2 N1_1.pole_mem_closure_half
  · have hbfin : b.life ≠ ⊤ := ne_top_of_le_ne_top htop (hl ▸ tsub_le_self)
    have hsum : t + b.life.toNNReal = a.life.toNNReal := by
      apply ENNReal.coe_injective
      rw [ENNReal.coe_add,ENNReal.coe_toNNReal hbfin,ENNReal.coe_toNNReal htop,hl,add_comm,
        tsub_add_cancel_of_le htL.le]
    rw [Stage.endPoint,Stage.endPoint,if_neg hbfin,if_neg htop,← hsum]
    exact tip_eq_all ha hb hWa hWb ha0 hb0 ht htL hl hshift b.life.toNNReal

/-- The restarted path maps under the exact selected zipChart to the actual
future after the stage's finite segment. -/
theorem future_eq_map {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hWa : Continuous a.W) (hWb : Continuous b.W) (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) (hl : b.life = a.life - t)
    (hshift : ∀ s : ℝ≥0, (s : ℝ≥0∞) < b.life → b.W s = a.W (t+s)-a.W t) :
    a.future t = b.path.map (a.zipChart t) := by
  obtain ⟨r,V,γ,hr,hV,hV0,hγ,hVE,-⟩ := exists_global_prefix ha hWa ha0 htL
  have hZ := (zipChart_of_global ht hγ hV hV0 hr hVE).1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hbg := good_of_generated hb
  have hbmem (u : unitInterval) : raw b u ∈ closure half := N3_2.trace_raw hb (by
    rw [N4_7Dim.trace_ofRaw]
    exact mem_range_self u)
  rw [future_eq_alive ha hWa ha0 ht htL,path_eq_raw hbg,N17_2Chart.map_ofRaw hK hbmem hZ]
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  change a.zipChart t (raw b u) = _
  rw [raw_apply,if_pos hbg,Stage.fromTime]
  split_ifs with hu
  · exact tip_eq_all ha hb hWa hWb ha0 hb0 ht htL hl hshift _
  · exact endpoint_eq ha hb hWa hWb ha0 hb0 ht htL hl hshift

end IGBlueprint.Lib.N4_6FutureMap
