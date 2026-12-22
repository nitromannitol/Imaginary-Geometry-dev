import IGBlueprint.Lib.N27_3_OwnPlane

/-! Node 27.3, `ownTests`: the plane law is carried to the level rays of the samples, and the
two backgrounds are joined. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_1

/-- **The plane case at the sample rays.** -/
theorem plane_sample {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid)
    {T' : Set (Curve × Fld N.middle.inside)} (hT' : MeasurableSet T')
    (hown : ∀ (o : Opening) (e : PlaneRay) (ρ s : ℝ)
      (J : Measure (Curve × Fld N.middle.inside)), -2 < ρ → o.a = e.lifted ρ s →
      o.usable N → (ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      o.tested N k J → ∀ᵐ y ∂J, y ∈ T')
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    {γ : Ω → Ray}
    (hlaw : HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r (H x)))
      (entrance (Seed.flow k 0 0)))
    (halign : ∀ᵐ ω ∂P, ∃ i : ℤ, ((e ω).addIndex i).aligned (Seed.flow k 0 0) (H ω) ∧
      γ ω = ((e ω).addIndex i).sequence)
    (s : ℝ) (j : ℕ) (w : ℂ) (r x : ℝ) :
    ∀ᵐ ω ∂P, s < Ray.endTime ⊤ (γ ω) j →
      ∀ o : Opening, o = ⟨(γ ω j).lifted (Seed.flow k 0 0).ρ s, w, r, x⟩ →
      o.usable N → o.unforced →
      ((Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      MapsTo (localCoord ((γ ω j).inv s) ∘ o.f)
        (closure (points N.outer.inside)) (points (exhauster ⊤ j)) →
      o.fromExit N (Seed.flow k 0 0) s ((γ ω j, H ω) : ExitPair ⊤) ∈ T' := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := N27_1.flow_good' hk
  have hcut := plane_aligned hk (fun z => ∀ o : Opening, o = ⟨z.1.lifted p.ρ s, w, r, x⟩ →
      o.usable N → o.unforced →
      ((Seed.flow k 0 0).ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
      o.fromExit N p s ((z.1, z.2) : ExitPair ⊤) ∈ T')
    (fun L hL J hSF hGeo hRaw => by
      letI := hSF
      exact plane_cut hk hN hT' hown hL hGeo hRaw s w r x) hlaw
  filter_upwards [hcut, halign] with ω hω hal
  obtain ⟨hg, hc, hQ⟩ := hω
  obtain ⟨i, hai, hγ⟩ := hal
  set a := (e ω).addIndex i with ha
  have hag : a.generated := fun T => N22_1.liftRay_geometric (hg T) i
  have hac : a ∈ N20_0.planeCont := N22_1.liftRay_cont hc i
  have hex := N29_1.exhauster_top
  have hV0 : (0 : ℂ) ∈ points (exhauster ⊤ j) := (hex.1 j).1.1
  have hbd : Bornology.IsBounded (points (exhauster ⊤ j)) :=
    (hex.1 j).1.2.2.1.isBounded.subset subset_closure
  set t := a.exitTime (exhauster ⊤ j) with ht
  have hγj : γ ω j = a.absolute t := by
    rw [hγ]
    rfl
  have hend : Ray.endTime ⊤ (γ ω) j = t := by
    show (γ ω j).exitTime (exhauster ⊤ j) = t
    rw [hγ]
    exact ExitChainAE.exitTime_exitRay hag hV0 hbd
  intro hs o ho hu hun hm hmaps
  rw [hend] at hs
  have hlift : (γ ω j).lifted p.ρ s = a.lifted p.ρ s := by
    rw [hγj]
    exact ExitChainStep.lifted_absolute hs.le
  rw [hlift] at ho
  have hmem' := hQ i hai o ho hu hun hm
  have hz : 0 < o.z.im := by linarith [hu.1.2.1, hu.1.2.2.1]
  have hzN : o.z ∉ closure (points N.inner.inside) := fun h => hu.2.2
    (closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2)) h)
  have h0 : (a.inward s).tip 0 = cis o.a.w := by
    have h1 : o.a = a.lifted p.ρ s := by rw [ho]
    rw [h1]
    exact CapExit.inward_tip_zero hag s p.ρ
  have good := MapBack.inward_good_at hag s
  have hmem : pt (o.inv ((a.inward s).tip (o.exitClock N (a.inward s)))) ∈ N.inner.edge.trace :=
    CapExit.exit_mem o hz N hN.1 good.2.1 good.2.2 good.1 h0 hzN
  have hinn : closure (points N.inner.inside) ⊆ closure (points N.outer.inside) :=
    closure_mono ((points_subset_of_within hN.2.2.2.1).trans
      (points_subset_of_within hN.2.2.2.2))
  have hmapsa : MapsTo (localCoord (a.inv s) ∘ o.f) (closure (points N.inner.inside))
      (points (exhauster ⊤ j)) := by
    have h1 := hmaps.mono_left hinn
    rwa [hγj, StopAgree.inv_absolute hs.le] at h1
  have hc' : s + (o.exitClock N (a.inward s) : ℝ) ≤ t :=
    ExitChainStep.cap_exit_le_exitTime_of_le hag o hz N hN.1 hV0 hbd h0 hmapsa hs.le
  have h1 := StopAgree.fromExit_absolute (e := a) (T := t) o N p hs.le hmem hc' (H ω)
  rw [hγj, h1]
  exact hmem'

/-- The own tests, where a force point of weight zero needs no matching. -/
theorem ownTests_weak {k : ℝ} (hk : flowing k) (N : Nest) (hN : N.valid) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      (∀ B : Launch, B.valid N → baseLaunch.matchesOn N k B →
        ∀ᵐ p ∂paired k B.word, G (B.localField N k p.2) = B.segment N p.1) ∧
      ∀ {Ω' : Type} [MeasurableSpace Ω'] (d : Background) (P : Measure Ω')
        (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω' → Fld d.U) (γ : Ω' → Fin 2 → Ray),
        OrdinaryFamily d k P z θ h γ → ∀ (i : Fin 2) (s : ℚ) (j : ℕ)
        (w : ℂ) (r x : ℝ) (T : Set (Curve × Fld N.middle.inside)),
        (∀ᵐ y ∂baseLaunch.experiment N k, y ∈ T) →
        ∀ᵐ ω ∂P,
          let U := around d.U (z i)
          let p := Seed.flow k 0 0
          let e := γ ω i j
          let o : Opening := ⟨e.lifted p.ρ s,w,r,x⟩
          let y := o.fromExit N p s (e,moveField U (z i) (θ i * p.σ) (h ω))
          (s : ℝ) < Ray.endTime U (γ ω i) j → o.usable N → o.unforced →
          (p.ρ = 0 ∨ baseLaunch.matchesOn N k o.model) →
          MapsTo (localCoord (e.inv s) ∘ o.f)
            (closure (points N.outer.inside)) (points (exhauster U j)) →
          G y.2 = y.1 ∧ y ∈ T := by
  obtain ⟨G, hG, huniv, hcore⟩ := own_core hk hN
  refine ⟨G, hG, huniv, ?_⟩
  intro Ω' _ d P z θ h γ hfam i s j w r x T hT
  obtain ⟨T', hT', hgood, hown⟩ := hcore T hT
  obtain ⟨-, hfit, hP, hlaw, hray, -⟩ := hfam
  obtain ⟨hzU, -, hcase⟩ := hray i
  dsimp only at hcase ⊢
  by_cases htop : d.U = ⊤
  · rw [if_pos htop] at hcase
    obtain ⟨e, hl, hal⟩ := hcase
    have hU : around d.U (z i) = ⊤ := by
      unfold around
      rw [if_pos htop]
    have hpl := plane_sample hk hN hT' hown (γ := fun ω => γ ω i) hl hal s j w r x
    rw [hU]
    filter_upwards [hpl] with ω hω
    intro hs hu hun hm hmaps
    exact hgood _ (hω hs _ rfl hu hun hm hmaps)
  · rw [if_neg htop] at hcase
    have hU : properData (around d.U (z i))
        (fun v => d.m (v + z i) + θ i * (Seed.flow k 0 0).σ) :=
      N25_1.properData_around hfit.1 hfit.2.1 htop hzU _
    have hprop := own_proper hk hN hU hT' hown s j w r x
    rw [← hcase.2] at hprop
    filter_upwards [ae_of_ae_map hcase.1 hprop] with ω hω
    intro hs hu hun hm hmaps
    exact hgood _ (hω hs _ rfl hu hun hm hmaps)

/-- **`ownTests`.** -/
theorem ownTests {k : ℝ} (hk : flowing k) : OwnTests k := by
  intro N hN
  obtain ⟨G, hG, huniv, h⟩ := ownTests_weak hk N hN
  refine ⟨G, hG, huniv, ?_⟩
  intro Ω' _ d P z θ h' γ hfam i s j w r x T hT
  filter_upwards [h d P z θ h' γ hfam i s j w r x T hT] with ω hω
  intro U p e o y hs hu hun hm hmaps
  exact hω hs hu hun (Or.inr hm) hmaps

end IGBlueprint.Lib.N27_3
