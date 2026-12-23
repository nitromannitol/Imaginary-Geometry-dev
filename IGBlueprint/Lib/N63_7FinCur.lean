import IGBlueprint.Lib.N63_7FinCmp
import IGBlueprint.Lib.N63_6FinCut
import IGBlueprint.Lib.N57_2FinOcc
import IGBlueprint.Lib.N47_3FinLim
import IGBlueprint.Lib.N63_6FinPre
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-!
# Node 63.7: the bank and the completed arrival up to the exit from a half-disk

`Pt`: a beginning of a curve is the image of a beginning of another curve. `pt_bank`: after a separating time the beginning of the outward bank is the
image under the chart `Fo c` of the beginning of the outward bank after the cut. `stop_same`: with 63.6 the bank and the completed arrival agree up to
the exit from the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N63_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked Clk exists_clocked ofFun_reparam ofFun_run map_ofFun)
open IGBlueprint.Lib.N57_2Fin (Stp Is Tb Bk Kap Rcut Ph Ph_mem Ph_cont liftC lift_ok wp lc lc_exp cover_wp)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

local notation "I" => unitInterval

theorem const_curve {F : ℝ → Sph} {x : Sph} (h : ∀ s ∈ Icc (0:ℝ) 1, F s = x) : Curve.ofFun F = Curve.ofFun fun _ => x :=
  N17_2Chart.ofFun_congr fun u => h u u.2

theorem mul_u {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : x * y ≤ 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- The beginning of a curve given by a function. -/
theorem part_begin {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) :
    (Curve.ofFun F).part 0 (φ β) = Curve.ofFun fun s => F (β * s) := by
  have hm : ∀ s ∈ Icc (0:ℝ) 1, β * s ∈ Icc (0:ℝ) 1 ∧ β * s ≤ β := fun s hs =>
    ⟨⟨mul_nonneg hβ.1 hs.1, mul_u hβ hs⟩, mul_le_of_le_one_right hβ.1 hs.2⟩
  have e : ∀ s ∈ Icc (0:ℝ) 1, F (β * s) = (Curve.ofFun F).run (φ (β * s)) := fun s hs => (h.run _ (hm s hs).1).symm
  show Curve.ofFun (fun s => (Curve.ofFun F).run (0 + (φ β - 0) * s)) = _
  simp only [zero_add, sub_zero]
  rcases (h.maps hβ).1.eq_or_lt with h0 | h0
  · rw [const_curve (x := (Curve.ofFun F).run 0) fun s _ => by rw [← h0, zero_mul],
      const_curve (F := fun s => F (β * s)) (x := (Curve.ofFun F).run 0) fun s hs => ?_]
    have h1 := h.mono (hm s hs).1 hβ (hm s hs).2
    rw [← h0] at h1
    show F (β * s) = _
    rw [e s hs, le_antisymm h1 (h.maps (hm s hs).1).1]
  · refine (ofFun_reparam (φ := fun s => φ (β * s) / φ β) (((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn) ⟨?_, ?_, ?_⟩ fun s hs => ?_).symm
    · intro s hs t ht hst
      exact div_le_div_of_nonneg_right (h.mono (hm s hs).1 (hm t ht).1 (mul_le_mul_of_nonneg_left hst hβ.1)) h0.le
    · intro s hs
      exact ⟨div_nonneg (h.maps (hm s hs).1).1 h0.le, (div_le_one h0).2 (h.mono (hm s hs).1 hβ (hm s hs).2)⟩
    · intro y hy
      obtain ⟨t, ht, he⟩ := h.surj (show φ β * y ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg h0.le hy.1, mul_u (h.maps hβ) hy⟩)
      have hb : 0 < β := hβ.1.lt_of_ne fun h1 => by rw [← h1, h.zero] at h0; exact lt_irrefl _ h0
      rcases le_or_gt t β with h1 | h1
      · refine ⟨t / β, ⟨div_nonneg ht.1 hb.le, (div_le_one hb).2 h1⟩, ?_⟩
        show φ (β * (t / β)) / φ β = y
        rw [mul_div_cancel₀ _ hb.ne', he, mul_div_cancel_left₀ _ h0.ne']
      · have h2 := h.mono hβ ht h1.le
        rw [he] at h2
        have h3 : y = 1 := le_antisymm hy.2 (by nlinarith)
        refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        show φ (β * 1) / φ β = y
        rw [mul_one, div_self h0.ne', h3]
    · show (Curve.ofFun F).run (φ β * (φ (β * s) / φ β)) = _
      rw [mul_div_cancel₀ _ h0.ne', e s hs]

/-- **The image of a beginning is a beginning of the image.** -/
theorem part_image {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) :
    ∃ b ∈ Icc (0:ℝ) 1, (c.map f).part 0 b = (c.part 0 β).map f ∧ (c.map f).run b = f (c.run β) := by
  have hc : ContinuousOn (fun s => f (c.run s)) (Icc 0 1) :=
    hf.comp (N17_2Window.continuous_run c).continuousOn fun s hs => ⟨s, hs, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_clocked hc
  refine ⟨φ β, hφ.maps hβ, ?_, hφ.run β hβ⟩
  have h1 := part_begin hφ hβ
  refine h1.trans ?_
  show _ = (Curve.ofFun fun s => c.run (0 + (β - 0) * s)).map f
  simp only [zero_add, sub_zero]
  exact (map_ofFun (F := fun s => c.run (β * s)) ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
    (hc.comp (f := fun s => β * s) (by fun_prop) fun s hs => ⟨mul_nonneg hβ.1 hs.1, mul_u hβ hs⟩)).symm

theorem first_or {c : Curve} {S : Set Sph} (hS : IsClosed S) : c.firstTime S = 1 ∨ c.run (c.firstTime S) ∈ S := by
  have hK : IsClosed (insert 1 {s ∈ I | c.run s ∈ S}) := by
    have h1 : IsClosed {s ∈ I | c.run s ∈ S} := isClosed_Icc.inter (hS.preimage (N17_2Window.continuous_run c))
    rw [← union_singleton]; exact h1.union isClosed_singleton
  have h2 : c.firstTime S ∈ insert 1 {s ∈ I | c.run s ∈ S} := hK.csInf_mem ⟨1, Or.inl rfl⟩ ⟨0, by
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hx.1.1⟩
  exact h2.imp id fun h => h.2

/-- The first time at a closed set which is visited. -/
theorem hit {c : Curve} {S : Set Sph} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : c.run t ∈ S) :
    c.firstTime S ≤ t ∧ c.run (c.firstTime S) ∈ S := by
  refine ⟨N4_1.firstTime_le ht h, (first_or hS).elim (fun h2 => ?_) id⟩
  have h3 : t = 1 := le_antisymm ht.2 (h2 ▸ N4_1.firstTime_le ht h)
  rw [h2, ← h3]; exact h

/-- A curve and its beginning up to a point of `S` have the same part before `S`. -/
theorem through_begin {c : Curve} {S : Set Sph} (hS : IsClosed S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : c.run t ∈ S) :
    (c.part 0 t).through S = c.through S :=
  N4_6ClosedHit.through_part ht (hit hS ht h).1 (hit hS ht h).2

/-! ### The bank after a separating time -/

theorem trace_begin {c : Curve} {β : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) : (c.part 0 β).trace ⊆ c.trace := by
  rw [N15_1.trace_part c le_rfl hβ.1 hβ.2]
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, ⟨hs.1, hs.2.trans hβ.2⟩, rfl⟩

theorem out_cont {v : ℂ} (hv : v ∈ H) {Z : BankPair} (h : ContinuousOn (coverDisk v) Z.closed) (e : Side) : ContinuousOn (coverOut v) (Z e).trace :=
  (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf v hv)).comp_continuousOn (h.mono (N47_2Fin.walk_closed e))

theorem cover_out {v : ℂ} (hv : v ∈ H) {x : Sph} (hx : x ∈ closure half) : coverOut v x ∈ closure half := by
  obtain ⟨p, hp, e⟩ := cov_le v hx
  show exchange (diskToHalf v (coverDisk v x)) ∈ _
  rw [e]
  exact N3_2.mapsTo_exchange (N47_2Fin.dth_mem hv hp)

variable {c : OneCut} {r' : Radial} {Z Z' : BankPair} {t : ℝ≥0}

/-- **After a separating time the beginnings of the two banks correspond.** -/
theorem pt_bank (hw : Whole c.r) (hA : AllGen c.r.W) (hc : N49_1Fin.Cu c) (h0 : c.r.W 0 = 2 * c.u.arg) (S : Stp c.r c.t r' c.v Z')
    (hZ : Is Z (liftC c.r)) (hO : ContinuousOn (coverDisk c.u) Z.closed) (ht : 0 < t) (hR : Rcut c.r (c.t + t)) (e : Side) :
    ∃ a ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc (0:ℝ) 1, (((Z e).map (coverOut c.u)).part 0 a = (((Z' e).map (coverOut c.v)).part 0 b).map (Fo c)) ∧
      ((Z' e).map (coverOut c.v)).trace ⊆ closure half ∧ ((Z e).map (coverOut c.u)).run a = toOut c.u (pt (c.r.tip (c.t + t))) ∧
      Fo c (((Z' e).map (coverOut c.v)).run b) = toOut c.u (pt (c.r.tip (c.t + t))) := by
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
  obtain ⟨κ', k'⟩ := N57_2Fin.exists_kap S.whole S.gen
  have hP := N47_2Fin.pre_of_ordered hZ.ord
  have hk := k.cut hA hw hR
  have hm : (liftC c.r).run (κ (c.t + t)) ∈ (Z e).trace := N57_2Fin.bank_through hP hk e
  have hs := congrFun (S.same hw hA hZ k k' ht hR) e
  have hZh : (Z e).trace ⊆ closure half := (N47_2Fin.walk_closed e).trans hZ.sub
  have hZh' : (Z' e).trace ⊆ closure half := (N47_2Fin.walk_closed e).trans S.is.sub
  have oZ := out_cont hc.u hO e
  have oZ' := out_cont hc.v_mem S.occ.2.1 e
  set τ := (Z e).firstTime {(liftC c.r).run (κ (c.t + t))} with hτ
  set τ' := (Z' e).firstTime {(liftC r').run (κ' t)} with hτ'
  have hτI : τ ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have hτI' : τ' ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have hs' : (Z e).part 0 τ = ((Z' e).part 0 τ').map (Ph c.r.W c.t) := hs
  obtain ⟨x, hx, hxe⟩ := hm
  have hrun : (Z e).run τ = wp (lc c.r (c.t + t)) := by
    rw [← k.run]; exact (hit isClosed_singleton hx hxe).2
  obtain ⟨a, ha, a1, a2⟩ := part_image oZ hτI
  obtain ⟨b, hb, b1, b2⟩ := part_image oZ' hτI'
  have hF := Fo_cont hc
  have htr' := trace_begin (c := Z' e) hτI'
  have hco : MapsTo (coverOut c.v) (closure half) (closure half) := fun q hq => cover_out hc.v_mem hq
  have hcov : ∀ q ∈ closure half, Fo c (coverOut c.v q) = coverOut c.u (Ph c.r.W c.t q) := fun q hq => Fo_cov hc hA h0 hq
  have hPh : ContinuousOn (Ph c.r.W c.t) (closure half) := Ph_cont hA
  have hend : coverOut c.u (wp (lc c.r (c.t + t))) = toOut c.u (pt (c.r.tip (c.t + t))) := by
    show toOut c.u (coverDisk c.u _) = _
    rw [cover_wp, lc_exp hA c.u h0]
  refine ⟨a, ha, b, hb, ?_, ?_, ?_, ?_⟩
  · rw [a1, b1, hs']
    have e1 : (((Z' e).part 0 τ').map (coverOut c.v)).map (Fo c) = ((Z' e).part 0 τ').map (Fo c ∘ coverOut c.v) :=
      N17_2Chart.map_map (N9_8.isClosed_trace _).isCompact isClosed_closure.isCompact subset_rfl (oZ'.mono htr') (hco.mono_left (htr'.trans hZh')) hF
    have hme : (Z e).part 0 τ = ((Z' e).part 0 τ').map (Ph c.r.W c.t) := hs'
    have e2 : (((Z' e).part 0 τ').map (Ph c.r.W c.t)).map (coverOut c.u) = ((Z' e).part 0 τ').map (coverOut c.u ∘ Ph c.r.W c.t) := by
      refine N17_2Chart.map_map (N9_8.isClosed_trace _).isCompact (N9_8.isClosed_trace (Z e)).isCompact subset_rfl (hPh.mono (htr'.trans hZh')) ?_ oZ
      intro q hq
      refine trace_begin hτI ?_
      rw [hs', N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl (hPh.mono (htr'.trans hZh'))]
      exact ⟨q, hq, rfl⟩
    rw [e1, e2]
    exact (N17_2Chart.map_congr (htr'.trans hZh') fun q hq => hcov q hq).symm
  · rw [N4_1.trace_map_compact (N9_8.isClosed_trace _).isCompact subset_rfl oZ']
    rintro _ ⟨q, hq, rfl⟩; exact hco (hZh' hq)
  · rw [a2, hrun, hend]
  · rw [b2, hcov _ (hZh' ⟨τ', hτI', rfl⟩)]
    have h1 : Ph c.r.W c.t ((Z' e).run τ') = (Z e).run τ := by
      have h2 := congrArg Curve.finish hs'
      have h3 : ContinuousOn (Ph c.r.W c.t) ((Z' e).part 0 τ').trace := hPh.mono (htr'.trans hZh')
      rw [N1_1J.part_finish, N63_6Fin.finish_mapK h3, N1_1J.part_finish] at h2
      exact h2.symm
    rw [h1, hrun, hend]

end IGBlueprint.Lib.N63_7Fin
