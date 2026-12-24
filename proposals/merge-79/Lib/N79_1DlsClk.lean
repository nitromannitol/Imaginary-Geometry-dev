import IGBlueprint.Lib.N79_1SndGraphBack
import IGBlueprint.Lib.N79_1SndJExtends
import IGBlueprint.Lib.N79_1Nest

/-!
# 79.1, `TailSame`: the clocks of stopped tails

`tail_clock`: a stopped tail `H` of `A` is run by the time of `A` itself. `nested_clock`: two nested simple curves with a
common point run together from there on, by a linear change of time.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dls

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology
open scoped Real Classical

/-- `f` sends no injective path of the strip of `J`, off the outer edge, to one point on an interval. -/
def NoStop (J : AnnularCut) (f : ℂ → ℂ) : Prop :=
  ∀ (z : ℝ → ℂ) (a b : ℝ), a < b → ContinuousOn z (Icc a b) → InjOn z (Icc a b) →
    (∀ x ∈ Icc a b, (z x).re ∈ Ico 0 J.modulus) → ∃ c ∈ Icc a b, f (z c) ≠ f (z a)

theorem noStop_comp {J : AnnularCut} {F Ψ Φc : ℂ → ℂ} (h : NoStop J Φc)
    (e : EqOn (F ∘ Ψ) Φc (closedStrip J.modulus)) : NoStop J Ψ := by
  intro z a b hab zc zi zm
  obtain ⟨c, hc, ne⟩ := h z a b hab zc zi zm
  have m : ∀ x ∈ Icc a b, z x ∈ closedStrip J.modulus := fun x hx => Ico_subset_Icc_self (zm x hx)
  refine ⟨c, hc, fun k => ne ?_⟩
  rw [← e (m c hc), ← e (m a (left_mem_Icc.2 hab.le))]
  exact congrArg F k

/-- The points of a curve in the strip and on the inner edge. -/
theorem strip_run {J : AnnularCut} (hJ : J.marked) {H : Curve} (h : H.trace ⊆ J.strip ∪ J.base) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : H.run u = pt (value (H.run u)) ∧ (value (H.run u)).re ∈ Ico 0 J.modulus := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  rcases h ⟨u, hu, rfl⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · rw [← e]
    exact ⟨rfl, le_of_lt hz.1, hz.2⟩
  · rw [← e]
    refine ⟨rfl, ?_⟩
    have hz' : z.re = 0 := hz
    show z.re ∈ Ico 0 J.modulus
    rw [hz']
    exact ⟨le_rfl, hm⟩

/-- The run of a finite curve is continuous in the plane. -/
theorem cont_value {H : Curve} (h : ∀ u ∈ Icc (0:ℝ) 1, H.run u = pt (value (H.run u))) :
    ContinuousOn (fun u => value (H.run u)) (Icc (0:ℝ) 1) := by
  refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
  exact (IGBlueprint.Lib.N17_2Window.continuous_run H).continuousOn.congr fun t ht => (h t ht).symm

/-- **The clock of a stopped tail.** -/
theorem tail_clock {I J : AnnularCut} (hJ : J.marked) {f : ℂ → ℂ} {A H : Curve} (hA : A.Simple)
    (cf : ContinuousOn f (closedStrip J.modulus)) (nf : NoStop J f) (h : IsStoppedTail I J f A H) :
    ∃ T₀ ∈ Ico (0:ℝ) 1, ∃ k : ℝ → ℝ, ContinuousOn k (Icc T₀ 1) ∧ StrictMonoOn k (Icc T₀ 1) ∧
      MapsTo k (Icc T₀ 1) (Icc 0 1) ∧ k T₀ = 0 ∧ k 1 = 1 ∧
      ∀ t ∈ Icc T₀ 1, A.run t = pt (f (value (H.run (k t)))) := by
  obtain ⟨⟨T₀, hT₀, e⟩, hs, -, -, htr⟩ := h
  have fin : ∀ u ∈ Icc (0:ℝ) 1, H.run u = pt (value (H.run u)) := fun u hu => (strip_run hJ htr hu).1
  have re : ∀ u ∈ Icc (0:ℝ) 1, (value (H.run u)).re ∈ Ico 0 J.modulus := fun u hu => (strip_run hJ htr hu).2
  have zc := cont_value fin
  have zi : InjOn (fun u => value (H.run u)) (Icc (0:ℝ) 1) := fun x hx y hy k =>
    hs hx hy (by rw [fin x hx, fin y hy]; exact congrArg pt k)
  set F : ℝ → Sph := fun u => pt (f (value (H.run u))) with hF
  have Fc : ContinuousOn F (Icc (0:ℝ) 1) :=
    OnePoint.continuous_coe.comp_continuousOn (cf.comp zc fun u hu => Ico_subset_Icc_self (re u hu))
  have Fn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a := by
    intro a b ha hab hb
    have sub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha hb
    obtain ⟨c, hc, ne⟩ := nf _ a b hab (zc.mono sub) (zi.mono sub) fun x hx => re x (sub hx)
    exact ⟨c, hc, fun k => ne (OnePoint.coe_injective k)⟩
  have e' : A.part T₀ 1 = Curve.ofFun F := e
  obtain ⟨Fi, F0, F1, Fim⟩ := IGBlueprint.Root79Back.rest_of hA hT₀ Fc Fn e'
  obtain ⟨k, k0, k1, kc, km, kI, hk, -⟩ := IGBlueprint.Lib.N79_1Nest.change_of_time (F := A.run) (G := F) hT₀.2.le zero_le_one
    (IGBlueprint.Lib.N79_1Nest.continuousOn_run A _) (IGBlueprint.Lib.N79_1Nest.injOn_run hA hT₀.1 le_rfl) Fc Fi Fim.symm F0.symm
  exact ⟨T₀, hT₀, k, kc, km, kI, k0, k1, fun t ht => (hk t ht).symm⟩

/-- **Two nested simple curves** run together from a common point on. -/
theorem nested_clock {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : C.Prefix D ∨ D.Prefix C) {a d : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (hd : d ∈ Ico (0:ℝ) 1) (e : C.run a = D.run d) :
    ∃ a₁ ∈ Ioc a 1, ∃ m > (0:ℝ), m * a = d ∧ ∀ s ∈ Icc a a₁, m * s ∈ Icc (0:ℝ) 1 ∧ D.run (m * s) = C.run s := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pos : ∀ {X Y : Curve} {τ : ℝ}, X.Simple → τ ∈ unitInterval → Y.part 0 τ = X → 0 < τ := by
    intro X Y τ hX hτ E
    refine lt_of_le_of_ne hτ.1 fun h0 => zero_ne_one (hX z o ?_)
    rw [← E, IGBlueprint.Lib.N1_1.part_run Y hτ z, IGBlueprint.Lib.N1_1.part_run Y hτ o, ← h0]
    simp
  have mul01 : ∀ {x y : ℝ}, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x * y ∈ Icc (0:ℝ) 1 := fun hx hy =>
    ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
  rcases h with ⟨τ, hτ, E⟩ | ⟨τ, hτ, E⟩
  · have τ0 := pos hC hτ E
    have r : ∀ s ∈ Icc (0:ℝ) 1, D.run (τ * s) = C.run s := fun s hs => by
      rw [← E, IGBlueprint.Lib.N1_1.part_run D hτ hs]
    have aI : a ∈ Icc (0:ℝ) 1 := ⟨ha.1, ha.2.le⟩
    refine ⟨1, ⟨ha.2, le_rfl⟩, τ, τ0, hD (mul01 hτ aI) ⟨hd.1, hd.2.le⟩ ((r a aI).trans e), fun s hs => ?_⟩
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hs.1, hs.2⟩
    exact ⟨mul01 hτ hs', r s hs'⟩
  · have τ0 := pos hD hτ E
    have r : ∀ s ∈ Icc (0:ℝ) 1, C.run (τ * s) = D.run s := fun s hs => by
      rw [← E, IGBlueprint.Lib.N1_1.part_run C hτ hs]
    have dI : d ∈ Icc (0:ℝ) 1 := ⟨hd.1, hd.2.le⟩
    have ad : a = τ * d := hC ⟨ha.1, ha.2.le⟩ (mul01 hτ dI) (e.trans (r d dI).symm)
    refine ⟨τ, ⟨by rw [ad]; nlinarith [hd.2], hτ.2⟩, τ⁻¹, inv_pos.2 τ0, by rw [ad]; field_simp, fun s hs => ?_⟩
    have hs' : τ⁻¹ * s ∈ Icc (0:ℝ) 1 := by
      refine ⟨mul_nonneg (inv_pos.2 τ0).le (ha.1.trans hs.1), ?_⟩
      rw [inv_mul_le_iff₀ τ0, mul_one]; exact hs.2
    refine ⟨hs', ?_⟩
    rw [← r _ hs', mul_inv_cancel_left₀ τ0.ne']

end IGBlueprint.Lib.N79_1Dls
