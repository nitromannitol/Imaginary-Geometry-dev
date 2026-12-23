import IGBlueprint.Lib.N39_3FinAsm
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N39_2FinReader
import IGBlueprint.Lib.N39_3FinShift
import IGBlueprint.Lib.N30_1FinKoebeBoundaryLimit
import IGBlueprint.Lib.N27_3K1One

/-!
# Node 39.3: the test reads two coupled rays

`exists_rays`: over the zero-boundary field of the ring `A` there are the two rays of the trial, independent given the field.
`ae_read`: the reading in a window `W ≤ V` is the fork if it is finished and stays in `W`. `ae_tst`: so is the test in `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N39_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N39_2Fin

theorem base_proper {A : RingDomain} (hA : A.valid) : properMean A.base 0 := by
  have hb := bdd_base A
  have hne : A.base ≠ ⊤ := fun h => by
    have h1 := compl_ne hb
    rw [h] at h1
    obtain ⟨x, hx⟩ := h1
    exact hx trivial
  have e : points A.base = N30_1FinKoebe.Ann A.lo A.hi := by
    ext v; rw [mem_base]; exact Iff.rfl
  have hc : IsConnected (points A.base) := e ▸ N30_1FinKoebe.bdry_isConnected_ann hA.1.le hA.2
  refine ⟨?_, hne, hc, fun x _ => (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) (s := univ)) x trivial⟩
  exact ⟨hc.nonempty, adm_bdd hb⟩

theorem exists_rays {θ : ℝ} {d : AnnularTrial} (hd : d.setup θ) {z : ℂ} (hz : z ∈ d.seeds) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → Fld d.A.base) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ := by
  obtain ⟨hVA, -, -, -, hs, -⟩ := hd
  have hp := base_proper hVA.2.1
  have hzV := hs (subset_closure hz)
  have hzA : z ∈ points d.A.base := by
    rw [mem_base] at hzV ⊢
    exact ⟨hVA.2.2.1.trans hzV.1, hzV.2.trans hVA.2.2.2⟩
  obtain ⟨Λ, hΛ, -⟩ := N27_5Fin.exists_family hk2 hp.1 hp.2.1 hp.2.2.1 (fun _ => z) (fun _ => hzA)
    fun i => d.angle θ (if i = 0 then 0 else 1)
  refine ⟨_, _, Λ, Prod.fst, fun e i => N28_2Fin.decR (e.2 i), hΛ.1, hΛ.2.1, hΛ.2.2.1, hΛ.2.2.2.1, fun i => ?_,
    IGBlueprint.Lib.N29_2.independentOver_precomp_map hΛ.2.2.2.2.2 (fun i : Fin 2 => (i : ℕ)) Fin.val_injective (fun _ => id)
      fun _ => measurable_id⟩
  have h1 := hΛ.2.2.2.2.1 (i : ℕ)
  have e : (if (i : ℕ) = 0 then (0 : Fin 2) else 1) = i := by fin_cases i <;> rfl
  have h2 : (fun j : ℕ => d.angle θ (if j = 0 then 0 else 1)) (i : ℕ) = d.angle θ i := congrArg (d.angle θ) e
  rw [h2] at h1
  exact h1

section

variable {θ : ℝ} {d : AnnularTrial} {z : ℂ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld d.A.base}
  {γ : Ω → Fin 2 → Ray}

theorem same_of (hO : OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ) :
    SameField (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ :=
  ⟨hO.1, hO.2.1, hO.2.2.1, hO.2.2.2.1, hO.2.2.2.2.1⟩

theorem law_of (hd : d.setup θ) (hO : OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ) :
    HasLawOn P h (gffLaw d.A.base 0) := by
  have h1 := hO.2.2.2.1
  rwa [show (Background.proper d.A.base 0).law = gffLaw d.A.base 0 from ite_eq_right (base_proper hd.1.2.1).2.1] at h1

theorem base_le (hd : d.setup θ) : d.V.base ≤ d.A.base := fun x hx => by
  have h1 := mem_base.1 (show x ∈ points d.V.base from hx)
  exact mem_base.2 ⟨hd.1.2.2.1.trans h1.1, h1.2.trans hd.1.2.2.2⟩

theorem seed_mem (hd : d.setup θ) (hz : z ∈ d.seeds) : z ∈ points d.V.base := hd.2.2.2.2.1 (subset_closure hz)

theorem ae_read (hd : d.setup θ) (hz : z ∈ d.seeds)
    (hO : OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ) {W : Window} (hW : W ≤ d.V.base) :
    ∀ᵐ x ∂P, d.observe (z, ⟨W, restrictField W (h x)⟩) =
      if d.stays z d.A.base W (γ x) then some (d.joint z d.A.base (γ x)) else none := by
  have ha : d.actual θ := hd.2.2.2.2.2.2.2.2.2.2.2.2
  exact (ha d.A.base W (hW.trans (base_le hd)) hW z ⟨hz, base_le hd (seed_mem hd hz)⟩ 0 (base_proper hd.1.2.1) P h γ
    (same_of hO)).1

theorem ae_rg (hd : d.setup θ) (hO : OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ) :
    ∀ᵐ x ∂P, ∀ i, N25_1Fin.Rg (.flow 2 0 0) (around d.A.base z) (γ x i) := by
  have := hO.2.2.1
  have hp := base_proper hd.1.2.1
  exact ae_all_iff.2 fun i => N25_1Fin.rg_proper (N27_3K1.laws_around hO.1 ⟨hp.1, hp.2.2.1, hp.2.1, hp.2.2.2⟩
    (hO.2.2.2.2.1 i).1 _) (N27_3K1.sample_law hp.2.1 (hO.2.2.2.2.1 i))

omit [MeasurableSpace Ω] in
theorem joint_compact {x : Ω} (hx : ∀ i, N25_1Fin.Rg (.flow 2 0 0) (around d.A.base z) (γ x i)) :
    IsCompact (d.joint z d.A.base (γ x)).union := by
  rw [fork_union]
  refine isCompact_iUnion fun i => ?_
  show IsCompact (Ray.front d.A.base z (γ x i) (d.duration i)).finiteTrace
  rw [N30_3FinAdv.front_eq (hx i)]
  exact (((hx i).adm _).compact_trace _).image (by fun_prop)

/-- **The test reads the fork.** -/
theorem ae_tst (hd : d.setup θ) (hz : z ∈ d.seeds)
    (hO : OrdinaryFamily (.proper d.A.base 0) 2 P (fun _ => z) (d.angle θ) h γ) {W : Window} (hW : W ≤ d.V.base) :
    ∀ᵐ x ∂P, tst d.observe W z (h x) =
      if d.stays z d.A.base W (γ x) then some (d.joint z d.A.base (γ x)) else none := by
  have hc : (points W)ᶜ.Nonempty := compl_ne ((bdd_base d.V).subset hW)
  filter_upwards [ae_all_iff.2 fun n => ae_read hd hz hO ((buf_le W n).trans hW), ae_rg hd hO] with x h1 h2
  by_cases hl : ∀ i, Ray.live (around d.A.base z) (γ x i) (d.duration i)
  · rw [tst_eq (joint_compact h2) hc (X := d.joint z d.A.base (γ x)) fun n => (h1 n).trans ?_]
    · by_cases hs : (d.joint z d.A.base (γ x)).union ⊆ points W
      · rw [ite_eq_left hs, ite_eq_left ⟨hl, hs⟩]
      · rw [ite_eq_right hs, ite_eq_right fun h => hs h.2]
    · by_cases hs : (d.joint z d.A.base (γ x)).union ⊆ points (AnnularTrial.buffered W n)
      · rw [ite_eq_left hs, ite_eq_left ⟨hl, hs⟩]
      · rw [ite_eq_right hs, ite_eq_right fun h => hs h.2]
  · rw [ite_eq_right fun h => hl h.1]
    unfold tst pick
    rw [ite_eq_right]
    rintro ⟨n, hn⟩
    exact hn ((h1 n).trans (ite_eq_right fun h => hl h.1))

end

end IGBlueprint.Lib.N39_3Fin
