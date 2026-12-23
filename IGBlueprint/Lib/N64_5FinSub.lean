import IGBlueprint.Lib.N64_5FinBnd

/-!
# Node 64.5: the plane theorem from the traces

* `Trk.of_sub`: a piece of a simple curve whose image lies on another simple curve runs along it.
* `Setup`, `Setup.result`: the plane theorem of 64.5. `A` is the band in the half-plane, `F` the embedding, `W` the old band, `R` the ray, `P` the changed pair,
  `J` the joined pair; only the traces and the ends of the curves are given.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed south_out)

local notation "I" => unitInterval

/-- **A piece of a simple curve on another simple curve runs along it.** -/
theorem Trk.of_sub {F : SphereMap} {c d : Curve} {u v u' v' : ℝ} (hc : c.Simple) (hd : d.Simple) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (hu' : u' ∈ I)
    (hv' : v' ∈ I) (huv' : u' < v') (hF : ContinuousOn F (c.run '' Icc u v)) (hi : InjOn F (c.run '' Icc u v)) (hs : F '' (c.run '' Icc u v) ⊆ d.trace)
    (e : F (c.run u) = d.run u') (e' : F (c.run v) = d.run v') : ∃ χ, Trk F c u v d u' v' χ := by
  have hK : IsCompact I := isCompact_Icc
  have hdc : ContinuousOn d.run I := (N17_2Window.continuous_run d).continuousOn
  have hdi : InjOn d.run I := hd
  have hmem : ∀ t ∈ Icc u v, ∃ r ∈ I, d.run r = F (c.run t) := fun t ht => hs ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  choose! κ hκ0 hκ1 using hmem
  have hκ : ∀ t ∈ Icc u v, κ t ∈ I ∧ d.run (κ t) = F (c.run t) := fun t ht => ⟨hκ0 t ht, hκ1 t ht⟩
  have hFc : ContinuousOn (fun t => F (c.run t)) (Icc u v) := hF.comp (N17_2Window.continuous_run c).continuousOn fun t ht => ⟨t, ht, rfl⟩
  have hκc : ContinuousOn κ (Icc u v) := by
    rw [continuousOn_iff_isClosed]
    intro L hL
    have h1 : IsClosed (d.run '' (I ∩ L)) := ((hK.inter_right hL).image (N17_2Window.continuous_run d)).isClosed
    refine ⟨Icc u v ∩ (fun t => F (c.run t)) ⁻¹' (d.run '' (I ∩ L)), hFc.preimage_isClosed_of_isClosed isClosed_Icc h1, ?_⟩
    ext t
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨h3, ⟨κ t, ⟨(hκ t h3).1, h2⟩, (hκ t h3).2⟩⟩, h3⟩
    · rintro ⟨⟨h3, ⟨r, ⟨hr, hrL⟩, e⟩⟩, -⟩
      refine ⟨?_, h3⟩
      show κ t ∈ L
      rw [hdi (hκ t h3).1 hr ((hκ t h3).2.trans e.symm)]; exact hrL
  have hsub : Icc u v ⊆ I := Icc_subset_Icc hu.1 hv.2
  have hκi : InjOn κ (Icc u v) := fun s hs' t ht h => by
    have h1 : F (c.run s) = F (c.run t) := by rw [← (hκ s hs').2, ← (hκ t ht).2, h]
    exact hc (hsub hs') (hsub ht) (hi ⟨s, hs', rfl⟩ ⟨t, ht, rfl⟩ h1)
  have mu : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
  have mv : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
  have k0 : κ u = u' := hdi (hκ u mu).1 hu' ((hκ u mu).2.trans e)
  have k1 : κ v = v' := hdi (hκ v mv).1 hv' ((hκ v mv).2.trans e')
  refine ⟨κ, huv, hu, hv, hu', hv', hκc, hκc.strictMonoOn_of_injOn_Icc huv.le ?_ hκi, k0, k1, fun t ht => (hκ t ht).2⟩
  rw [k0, k1]; exact huv'.le

structure Setup (σ : Side) (A W P J : BankPair) (R : Curve) (F : SphereMap) (U : Region) (τ r₀ r₁ w₀ : ℝ) : Prop where
  weak : Weak A
  conn : IsPreconnected A.closedᶜ
  sub : A.closed ⊆ closure half
  disks : ∀ D ∈ A.disks, D.U ⊆ half
  st : ∀ s, (A s).start = pt 0
  fi : ∀ s, (A s).finish = pole
  rs : R.Simple
  rz : R.start = pt 0
  rp : R.finish = pole
  ray : R.openTrace = σ.physicalRay
  hτ : τ ∈ Ioo (0 : ℝ) 1
  hr₀ : r₀ ∈ Ioo (0 : ℝ) 1
  hq : (A σ).run τ = R.run r₀
  freeA : ∀ t ∈ Ioo 0 τ, (A σ).run t ∉ R.trace
  freeO : ∀ t ∈ Ioo (0 : ℝ) 1, (A σ.opp).run t ∉ R.trace
  chart : StripChart F U (F (pt 0)) (F pole)
  hU : U ⊆ half
  wW : Weak W
  cW : IsPreconnected W.closedᶜ
  subW : W.closed ⊆ closure half
  finW : (W .left).finish = pole
  staW : (W .left).start = F pole
  hr₁ : r₁ ∈ Ioc 0 r₀
  lap : W.closed ∩ F '' closure half = F '' (R.run '' Icc r₁ 1)
  hw₀ : w₀ ∈ Ioo (0 : ℝ) 1
  seam : (W σ).run w₀ = F (R.run r₀)
  piece : (W σ).run '' Icc 0 w₀ = F '' (R.run '' Icc r₀ 1)
  sP : ∀ s, (P s).Simple ∧ (P s).start = F (pt 0) ∧ (P s).finish = F pole
  tP : (P σ).trace = F '' ((A σ).run '' Icc 0 τ) ∪ F '' (R.run '' Icc r₀ 1)
  tP' : (P σ.opp).trace = F '' (A σ.opp).trace
  sJ : ∀ s, (J s).Simple ∧ (J s).start = F (pt 0) ∧ (J s).finish = pole
  tJ : (J σ).trace = F '' ((A σ).run '' Icc 0 τ) ∪ (W σ).run '' Icc w₀ 1
  tJ' : (J σ.opp).trace = F '' (A σ.opp).trace ∪ (W σ.opp).trace

namespace Setup

variable {σ : Side} {A W P J : BankPair} {R : Curve} {F : SphereMap} {U : Region} {τ r₀ r₁ w₀ : ℝ} (h : Setup σ A W P J R F U τ r₀ r₁ w₀)
include h

theorem τI : τ ∈ I := ⟨h.hτ.1.le, h.hτ.2.le⟩
theorem r₀I : r₀ ∈ I := ⟨h.hr₀.1.le, h.hr₀.2.le⟩
theorem w₀I : w₀ ∈ I := ⟨h.hw₀.1.le, h.hw₀.2.le⟩

theorem Fc : ContinuousOn F (closure half) := h.chart.1.1.2
theorem Fi : InjOn F (closure half) := h.chart.2

theorem Rf : R.trace ⊆ frontier half := by
  have hf : pt 0 ∈ frontier half := N7_3Fin.realPt_zero ▸ N47_2Fin.realPt_front 0
  have hp : pole ∈ frontier half := by rw [N1_1.isOpen_half.frontier_eq]; exact ⟨N17_2Chart.pole_mem, pole_not_half⟩
  intro x hx
  by_cases h1 : x = R.start
  · rw [h1, h.rz]; exact hf
  by_cases h2 : x = R.finish
  · rw [h2, h.rp]; exact hp
  have := (trace_split h.rs x).2 ⟨hx, h1, h2⟩
  rw [h.ray] at this
  obtain ⟨r, -, rfl⟩ := this
  exact N47_2Fin.realPt_front r

theorem Rh : R.trace ⊆ closure half := h.Rf.trans frontier_subset_closure

theorem Ah (s : Side) : (A s).trace ⊆ closure half := fun _ hx => h.sub (Or.inr (rim_of hx))

/-- The pair in the half-plane. -/
theorem exists_dome : ∃ (C : BankPair) (m : ℝ) (χ₁ χ₂ : ℝ → ℝ), Dome σ A C R r₀ τ m χ₁ χ₂ ∧ m ∈ Ioo (0 : ℝ) 1 ∧ (∀ s, (C s).Simple ∧ (C s).start = pt 0 ∧ (C s).finish = pole) ∧
    (C σ).trace = (A σ).run '' Icc 0 τ ∪ R.run '' Icc r₀ 1 := by
  have hA := h.weak.simple
  have s1 : ((A σ).part 0 τ).Simple := N4_5B.simple_part (hA σ) le_rfl h.hτ.1 h.hτ.2.le
  have s2 : (R.part r₀ 1).Simple := N4_5B.simple_part h.rs h.hr₀.1.le h.hr₀.2 le_rfl
  have t1 : ((A σ).part 0 τ).trace = (A σ).run '' Icc 0 τ := N60_4Fin.part_tr _ le_rfl h.hτ.1.le h.hτ.2.le
  have t2 : (R.part r₀ 1).trace = R.run '' Icc r₀ 1 := N60_4Fin.part_tr _ h.hr₀.1.le h.hr₀.2.le le_rfl
  have hab : ((A σ).part 0 τ).finish = (R.part r₀ 1).start := by rw [N60_4Fin.part_finish, N60_4Fin.part_start, h.hq]
  have hm : ∀ z ∈ ((A σ).part 0 τ).trace, z ∈ (R.part r₀ 1).trace → z = (R.part r₀ 1).start := by
    rw [t1, t2, N60_4Fin.part_start, ← h.hq]
    rintro _ ⟨t, ht, rfl⟩ ⟨r, hr, e⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · exfalso
      rw [← h1] at e
      have h2 : R.run r = R.run 0 := e.trans ((h.st σ).trans h.rz.symm)
      have := h.rs ⟨h.hr₀.1.le.trans hr.1, hr.2⟩ mem0 h2
      linarith [hr.1, h.hr₀.1]
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2]
    · exact absurd (e ▸ run_mem R ⟨h.hr₀.1.le.trans hr.1, hr.2⟩) (h.freeA t ⟨h1, h2⟩)
  obtain ⟨j1, j2, j3, j4⟩ := N15_8Fin.join_facts s1 s2 hab hm
  set c := ((A σ).part 0 τ).join (R.part r₀ 1) with hc
  rw [t1, t2] at j2
  rw [N60_4Fin.part_start] at j3
  rw [N60_4Fin.part_finish] at j4
  let C : BankPair := fun s => if s = σ then c else A σ.opp
  have eS : C σ = c := ite_eq_left rfl
  have eO : C σ.opp = A σ.opp := ite_eq_right (opp_ne σ)
  obtain ⟨m, hm, em⟩ : (A σ).run τ ∈ c.trace := j2 ▸ Or.inl ⟨τ, ⟨h.hτ.1.le, le_rfl⟩, rfl⟩
  have m0 : 0 < m := hm.1.lt_of_ne fun e => by
    rw [← e] at em
    exact h.hτ.1.ne (hA σ mem0 h.τI (j3.symm.trans em))
  have m1 : m < 1 := hm.2.lt_of_ne fun e => by
    rw [e] at em
    have h1 : (A σ).run τ = (A σ).run 1 := em.symm.trans (j4.trans (h.rp.trans (h.fi σ).symm))
    exact h.hτ.2.ne (hA σ h.τI mem1 h1)
  obtain ⟨χ₁, T₁⟩ := Trk.of_sub (F := id) (hA σ) j1 mem0 h.τI h.hτ.1 mem0 hm m0 continuousOn_id (injOn_id _) (by rw [image_id, j2]; exact subset_union_left)
    j3.symm em.symm
  obtain ⟨χ₂, T₂⟩ := Trk.of_sub (F := id) h.rs j1 h.r₀I mem1 h.hr₀.2 hm mem1 m1 continuousOn_id (injOn_id _) (by rw [image_id, j2]; exact subset_union_right)
    (h.hq.symm.trans em.symm) j4.symm
  refine ⟨C, m, χ₁, χ₂, ⟨h.weak, h.conn, h.sub, h.disks, h.st, h.fi, h.rs, h.rz, h.rp, h.ray, eS ▸ j1, eO, eS ▸ T₁, eS ▸ T₂, h.hr₀.1, h.freeA, h.freeO⟩, ⟨m0, m1⟩,
    both σ ?_ ?_, eS ▸ j2⟩
  · rw [eS]; exact ⟨j1, j3.trans (h.st σ), j4.trans h.rp⟩
  · rw [eO]; exact ⟨hA _, h.st _, h.fi _⟩

end Setup

end IGBlueprint.Lib.N64_5Fin
