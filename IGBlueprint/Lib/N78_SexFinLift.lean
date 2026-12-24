import IGBlueprint.Lib.N78_SexFinDefs
import IGBlueprint.Lib.N78_SexFinRing
import IGBlueprint.Lib.N78_FlfFinPath
import IGBlueprint.Lib.N77_5Tips

/-!
# 78.1, the lift of the second path: everything except the place of landing

`exists_lift`: from `SideStep` and `MarkStep` the piece of the second path after `O` lifts to a simple path of the closed strip from the height of the force,
which meets the outer edge at its end only and keeps off the two marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N78_SexFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CrossPath (startPt mark Lifted Ordering)
open IGBlueprint.Lib.N78_CutMap
open IGBlueprint.Lib.N78_FlfFin (exists_line exists_log along deck_deck deck_zero deck_re deck_inj logPoint_deck)

variable {I : AnnularCut} {x : DirectedPair} {a b : Passage} {s t₁ t₂ : ℝ}

theorem piece_cont (B : Curve) (t₁ t₂ : ℝ) : Continuous (piece B t₁ t₂) :=
  (N17_2Window.continuous_run B).comp (by fun_prop)

theorem stub_ends (hC : CutOf I x.1 s) (hP : PairOf a b x s) : I.stub.start = pt 0 ∧ I.stub.finish ≠ pt 0 := by
  constructor
  · have hgen := hP.geo.2.1
    obtain ⟨p, hp, hv⟩ := N23_1.prefix_raw_values hgen s
    rw [hC.stub, show orderedPrefix x.1 s = (coordinateRay x.1).prefixTo s from rfl, hp, N4_3Rep.start_ofRaw]
    have := hv 0
    simpa [N24_5Ray.arcFun] using this
  · obtain ⟨z, hz, hf, -⟩ := N77_5Tips.tip_data hP.first.1 hP.geo hP.tip
    rw [hC.stub, hf]
    exact fun h => hz (OnePoint.coe_injective h)

/-- The second path in terms of its line. -/
theorem second_line (hP : PairOf a b x s) : ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioo 0 1) ∧ StrictMonoOn σ (Ioo 0 1) ∧
    Continuous b.pos ∧ Function.Injective b.pos ∧ ∀ τ ∈ Ioo (0:ℝ) 1, x.2.run τ = pt (exp (b.pos (σ τ))) := by
  have hc := (N77_2Fin.cuts_of_ordered hP.lifts).2
  obtain ⟨e, -, hB, -, -, h3⟩ := N77_2Fin.stub_of_lift hc hP.lifts.2.1
  obtain ⟨⟨σ, h1, h2, -, h4⟩, -⟩ := exists_line hc hP.lifts.2.1 (hB.stub h3) 0
  exact ⟨σ, h1, h2, hc.line.cont, hc.line.inj, h4⟩

/-- The only time of the visit of `O`. -/
theorem Exits.time (hE : Exits I x t₁ t₂) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (h : piece x.2 t₁ t₂ u = startPt I true) : u = 0 := by
  have h1 : t₁ ∈ x.2.times (startPt I true) := by rw [hE.once]; rfl
  have hd := sub_pos.2 hE.lt
  have h2 : t₁ + (t₂ - t₁) * u ∈ x.2.times (startPt I true) := by
    refine ⟨⟨add_nonneg h1.1.1 (mul_nonneg hd.le hu.1), ?_⟩, h⟩
    have := mul_le_of_le_one_right hd.le hu.2
    linarith [hE.le_one]
  rw [hE.once] at h2
  have h3 : t₁ + (t₂ - t₁) * u = t₁ := h2
  exact (mul_eq_zero.1 (by linarith : (t₂ - t₁) * u = 0)).resolve_left hd.ne'

/-- The fields of a lift, without the place of landing. -/
structure Rise (I : AnnularCut) (B : Curve) (t₁ t₂ : ℝ) (β : ℝ → ℂ) : Prop where
  cont : ContinuousOn β (Icc 0 1)
  inj : InjOn β (Icc 0 1)
  start : β 0 = (I.force : ℂ) * Complex.I
  closed : ∀ u ∈ Icc (0:ℝ) 1, (β u).re ∈ Icc 0 I.modulus
  before : ∀ u ∈ Ico (0:ℝ) 1, (β u).re ≠ I.modulus
  finish : (β 1).re = I.modulus
  off : ∀ u ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, ∀ e : Bool, β u ≠ deck j ((mark I e : ℂ) * Complex.I)
  reads : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β u) = piece B t₁ t₂ u
  free : ∀ u ∈ Icc (0:ℝ) 1, u ∈ closure {t | t ∈ Icc (0:ℝ) 1 ∧ β t ∈ I.openStrip}

theorem exists_lift (hS : SideStep) (hM : MarkStep) (hC : CutOf I x.1 s) (hP : PairOf a b x s) (hE : Exits I x t₁ t₂)
    (h1 : t₂ < 1) (hout : x.2.run t₂ ∉ I.outer.region) (htip : I.stub.finish ∉ x.2.trace) :
    ∃ β : ℝ → ℂ, Rise I x.2 t₁ t₂ β := by
  obtain ⟨h0, hne⟩ := stub_ends hC hP
  obtain ⟨f, hR, hmap⟩ := ring_data hC.marked h0 hne
  obtain ⟨hd, hLC⟩ := hS I x a b s t₁ t₂ hC hP hE
  have hF : stubFill I.stub ⊆ I.outer.region := hC.marked.2.1
  obtain ⟨β₀, hβc, hβr, hβre, hβlt, hβ1, hβf, -⟩ := N78_RingLift.lift_closed hC.marked.1 hF hR
    (piece_cont x.2 t₁ t₂).continuousOn hE.inside (by simpa [piece] using hout) hd (fun u hu _ => hLC u hu)
  have hread : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (β₀ u) = piece x.2 t₁ t₂ u := fun u hu => by
    rw [← hβr u hu, ← hmap]; rfl
  obtain ⟨k, hk⟩ := hM I x a b s t₁ t₂ hC hP hE β₀ hβc.continuousOn hβre hread
  have t0 : 0 ≤ t₁ := by
    have : t₁ ∈ x.2.times (startPt I true) := by rw [hE.once]; rfl
    exact this.1.1
  have hdt := sub_pos.2 hE.lt
  have hrd : ∀ u ∈ Icc (0:ℝ) 1, I.logPoint (deck (-k) (β₀ u)) = piece x.2 t₁ t₂ u := fun u hu => by
    rw [logPoint_deck]; exact hread u hu
  have hcd : ContinuousOn (fun u => deck (-k) (β₀ u)) (Icc 0 1) :=
    ((N78_FlfFin.deck_cont (-k)).comp hβc).continuousOn
  have hre : ∀ u ∈ Icc (0:ℝ) 1, (deck (-k) (β₀ u)).re ∈ Icc 0 I.modulus := fun u hu => by
    rw [deck_re]; exact hβre u hu
  have hst : deck (-k) (β₀ 0) = (I.force : ℂ) * Complex.I := by
    rw [hk, deck_deck, neg_add_cancel, deck_zero]
  have hO : ∀ u ∈ Icc (0:ℝ) 1, deck (-k) (β₀ u) = (I.force : ℂ) * Complex.I → u = 0 := fun u hu e =>
    hE.time hu (by rw [← hrd u hu, e]; rfl)
  refine ⟨fun u => deck (-k) (β₀ u), hcd, ?_, hst, hre, ?_, ?_, ?_, hrd, ?_⟩
  · -- one to one, by the logarithm of the reading
    obtain ⟨σ, σc, σm, bc, bi, hrun⟩ := second_line hP
    obtain ⟨Λ, hΛ, hΛe, -⟩ := exists_log hC.marked
    have hT : ∀ u ∈ Ioc (0:ℝ) 1, t₁ + (t₂ - t₁) * u ∈ Ioo (0:ℝ) 1 := fun u hu => by
      have := mul_le_of_le_one_right hdt.le hu.2
      exact ⟨add_pos_of_nonneg_of_pos t0 (mul_pos hdt hu.1), by linarith⟩
    obtain ⟨-, n, hn⟩ := along hΛ hΛe (S := Ioc (0:ℝ) 1) isPreconnected_Ioc
      (α := fun u => b.pos (σ (t₁ + (t₂ - t₁) * u))) (hcd.mono Ioc_subset_Icc_self)
      (bc.comp_continuousOn (σc.comp (by fun_prop) hT)) (fun u hu => hre u (Ioc_subset_Icc_self hu))
      (fun u hu => by rw [hrd u (Ioc_subset_Icc_self hu)]; exact hrun _ (hT u hu))
    intro u hu v hv e
    have e' : deck (-k) (β₀ u) = deck (-k) (β₀ v) := e
    rcases hu.1.eq_or_lt with h | h
    · subst h
      exact (hO v hv (e'.symm.trans hst)).symm
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'
      exact hO u hu (e'.trans hst)
    have h2 := hn u ⟨h, hu.2⟩
    rw [e', hn v ⟨h', hv.2⟩] at h2
    have h3 := σm.injOn (hT v ⟨h', hv.2⟩) (hT u ⟨h, hu.2⟩) (bi (deck_inj _ h2))
    exact (mul_left_cancel₀ hdt.ne' (add_left_cancel h3)).symm
  · intro u hu
    show (deck (-k) (β₀ u)).re ≠ _
    rw [deck_re]; exact (hβlt u hu).ne
  · show (deck (-k) (β₀ 1)).re = _
    rw [deck_re]; exact hβ1
  · intro u hu j e he
    have huI := Ioo_subset_Icc_self hu
    have h2 := hrd u huI
    rw [show deck (-k) (β₀ u) = _ from he, logPoint_deck] at h2
    cases e
    · have h3 : I.logPoint ((I.driver : ℂ) * Complex.I) = piece x.2 t₁ t₂ u := h2
      rw [hC.marked.2.2.2.2.2.1] at h3
      refine htip ⟨t₁ + (t₂ - t₁) * u, ⟨add_nonneg t0 (mul_nonneg hdt.le huI.1), ?_⟩, h3.symm⟩
      have := mul_le_of_le_one_right hdt.le huI.2
      linarith
    · exact hu.1.ne' (hE.time huI h2.symm)
  · intro u hu
    have hsub : N78_RingLift.freeTimes I.outer I.stub (piece x.2 t₁ t₂) ⊆
        {t | t ∈ Icc (0:ℝ) 1 ∧ deck (-k) (β₀ t) ∈ I.openStrip} := by
      intro t ht
      refine ⟨ht.1, ?_⟩
      show (deck (-k) (β₀ t)).re ∈ Ioo 0 I.modulus
      rw [deck_re]; exact hβf t ht
    exact closure_mono hsub (hd hu)

end IGBlueprint.Lib.N78_SexFin
