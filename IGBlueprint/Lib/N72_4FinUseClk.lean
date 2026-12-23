import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 72.4, the restarts: the clocks of a path and of its restart

`Th a θ`: `θ s` is the time of the curve `a.path` at the capacity time `s`. `rest_part`: a part of the path after the time `q` is the image of a part of the restarted path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Use

attribute [-instance] curveTopology

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)

variable {a X : Stage} {w : Word} {q : ℝ≥0}

/-- **The clock of the path of a stage.** -/
structure Th (a : Stage) (θ : ℝ≥0 → ℝ) : Prop where
  mono : StrictMono θ
  zero : θ 0 = 0
  lt : ∀ s, θ s < 1
  surj : ∀ r ∈ Ico (0:ℝ) 1, ∃ s, θ s = r
  run : ∀ s, a.path.run (θ s) = pt (a.η s)
  cont : Continuous a.η

theorem exists_th (h : Reg w a) (hl : a.life = ⊤) : ∃ θ, Th a θ := by
  obtain ⟨τ, A, hr⟩ := N62_8Fin.stage_clock h (by rw [hl]; exact ENNReal.zero_lt_top) 1
  have hs : ∀ s : ℝ≥0, ∃ u ∈ Ico (0:ℝ) 1, τ u = s := fun s => A.surj s (by rw [hl]; exact ENNReal.coe_lt_top)
  choose θ h1 h2 using hs
  have h0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  refine ⟨θ, fun s t hst => ?_, ?_, fun s => (h1 s).2, fun r hr => ⟨τ r, A.mono.injOn (h1 _) hr (h2 _)⟩, fun s => ?_, h.cont⟩
  · by_contra hn
    have := A.mono.monotoneOn (h1 t) (h1 s) (not_lt.1 hn)
    rw [h2, h2] at this
    exact absurd hst (not_lt.2 this)
  · exact A.mono.injOn (h1 _) h0 ((h2 0).trans A.zero.symm)
  · rw [hr _ (h1 s), h2]

namespace Th
variable {θ : ℝ≥0 → ℝ} (h : Th a θ)
include h

theorem nonneg (s : ℝ≥0) : 0 ≤ θ s := by rw [← h.zero]; exact h.mono.monotone zero_le

theorem mem (s : ℝ≥0) : θ s ∈ Ico (0:ℝ) 1 := ⟨h.nonneg s, h.lt s⟩

/-- A part of the path in capacity time. -/
theorem part {s t : ℝ≥0} (hst : s < t) : a.path.part (θ s) (θ t) = Curve.ofFun fun u => pt (a.η (s + (t - s) * u.toNNReal)) := by
  have hd : 0 < θ t - θ s := sub_pos.2 (h.mono hst)
  have h0 : 0 < t - s := tsub_pos_of_lt hst
  symm
  refine N62_7Fin.ofFun_reparam (g := fun u => a.path.run (θ s + (θ t - θ s) * u)) (φ := fun u => (θ (s + (t - s) * u.toNNReal) - θ s) / (θ t - θ s))
    (((N60_4Fin.run_cont _).comp (by fun_prop)).continuousOn) ⟨fun u _ v _ huv => ?_, fun u hu => ⟨?_, ?_⟩, fun v hv => ?_⟩ fun u _ => ?_
  · have : u.toNNReal ≤ v.toNNReal := Real.toNNReal_le_toNNReal huv
    refine div_le_div_of_nonneg_right (sub_le_sub_right (h.mono.monotone ?_) _) hd.le
    gcongr
  · exact div_nonneg (sub_nonneg.2 (h.mono.monotone le_self_add)) hd.le
  · refine (div_le_one hd).2 (sub_le_sub_right (h.mono.monotone ?_) _)
    have : u.toNNReal ≤ 1 := by rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal hu.2
    calc s + (t - s) * u.toNNReal ≤ s + (t - s) * 1 := by gcongr
      _ = t := by rw [mul_one, add_tsub_cancel_of_le hst.le]
  · have m : θ s + (θ t - θ s) * v ∈ Ico (0:ℝ) 1 := ⟨add_nonneg (h.nonneg s) (mul_nonneg hd.le hv.1), by nlinarith [hv.2, h.lt t]⟩
    obtain ⟨r, hr⟩ := h.surj _ m
    have h1 : s ≤ r := by
      by_contra hn
      have := h.mono (not_le.1 hn)
      rw [hr] at this; nlinarith [mul_nonneg hd.le hv.1]
    have h2 : r ≤ t := by
      by_contra hn
      have := h.mono (not_le.1 hn)
      rw [hr] at this; nlinarith [hv.2]
    have e : s + (t - s) * (((r - s) / (t - s) : ℝ≥0) : ℝ).toNNReal = r := by
      rw [Real.toNNReal_coe, mul_div_cancel₀ _ h0.ne', add_tsub_cancel_of_le h1]
    refine ⟨((r - s) / (t - s) : ℝ≥0), ⟨NNReal.coe_nonneg _, ?_⟩, ?_⟩
    · exact_mod_cast (div_le_one h0).2 (tsub_le_tsub_right h2 s)
    · show (θ (s + (t - s) * (((r - s) / (t - s) : ℝ≥0) : ℝ).toNNReal) - θ s) / (θ t - θ s) = v
      rw [e, hr, add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
  · show a.path.run (θ s + (θ t - θ s) * ((θ (s + (t - s) * u.toNNReal) - θ s) / (θ t - θ s))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h.run]

/-- The path up to a time. -/
theorem run_image {t : ℝ≥0} : a.path.run '' Icc 0 (θ t) = (fun s => pt (a.η s)) '' Icc 0 t := by
  ext p; constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, rfl⟩ := h.surj r ⟨hr.1, hr.2.trans_lt (h.lt t)⟩
    exact ⟨s, ⟨zero_le, h.mono.le_iff_le.1 hr.2⟩, (h.run s).symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨θ s, ⟨h.nonneg s, h.mono.monotone hs.2⟩, h.run s⟩

end Th

/-- **The part after a restart.** -/
theorem rest_part {b : Stage} (R : N43_1Fin.Rst X b q) {θ θ' : ℝ≥0 → ℝ} (h : Th X θ) (h' : Th b θ') (hb : b.path.trace ⊆ closure half) {s : ℝ≥0} (hs : 0 < s) :
    X.path.part (θ q) (θ (q + s)) = (b.path.part 0 (θ' s)).map (X.zipChart q) := by
  have hZ := R.unzip_spec.1
  have e1 := h.part (show q < q + s from lt_add_of_pos_right q hs)
  have e2 := h'.part hs
  rw [h'.zero] at e2
  rw [e1, e2]
  have hc : ContinuousOn (fun u : ℝ => pt (b.η (0 + (s - 0) * u.toNNReal))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (h'.cont.comp (by fun_prop))).continuousOn
  have hm : MapsTo (fun u : ℝ => pt (b.η (0 + (s - 0) * u.toNNReal))) (Icc 0 1) (closure half) := fun u _ => by
    refine hb ?_
    show pt (b.η (0 + (s - 0) * u.toNNReal)) ∈ _
    rw [← h'.run]; exact ⟨_, ⟨h'.nonneg _, (h'.lt _).le⟩, rfl⟩
  rw [N62_7Fin.map_ofFun hc (hZ.comp hc hm)]
  congr 1
  funext u
  have := N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift (0 + (s - 0) * u.toNNReal)
  show _ = X.zipChart q (pt (b.η (0 + (s - 0) * u.toNNReal)))
  rw [this, add_tsub_cancel_left, zero_add, tsub_zero]

end IGBlueprint.Lib.N72_4Fin.Use
