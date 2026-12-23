import IGBlueprint.Lib.N78_MscArc
import IGBlueprint.Lib.N77_5FinFstKepLen
import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N7_3Pocket

/-! Node 78.1, the Markov step, `SideChartStep`: the traversal of a lens by the middle line, with its two ends.
`Tra l b X χ`: the chord `X` in the lens is the line `b` at the times `χ`, and every point of the closed lens on `b` is on `X`.
`exists_tra`: this holds for ordered lifts. `Tra.good`: the traversal is a simple chord of the half plane. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function
open scoped Real

namespace IGBlueprint.E3.Msc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N77_2Fin (Core proper_deck)

variable {a b : Passage} {l : Lens} {X : Curve} {χ : ℝ → ℝ}

structure Tra (l : Lens) (b : Passage) (X : Curve) (χ : ℝ → ℝ) : Prop where
  mem : ∀ u ∈ Icc (0 : ℝ) 1, X.run u ∈ closure half
  time : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ Icc (0 : ℝ) 1
  mono : StrictMonoOn χ (Icc 0 1)
  val : ∀ u ∈ Icc (0 : ℝ) 1, l.chart (X.run u) = pt (lineArc b.pos (χ u))
  hit : ∀ x ∈ closure half, l.chart x ∈ arcSet b.pos → x ∈ X.trace
  zero : X.run 0 = pt 0
  one : X.run 1 = pole

theorem exists_tra (h : Core a.pos b.pos) (hl : l.incident a (a.translate 1)) :
    ∃ χ, Tra l b (l.traversal b.packedLine) χ := by
  have hpart := N77_1Fin.Lin.part h
  have hb := h.lg
  have hL := N77_1Fin.Lin.lift_ok h hl
  have hcc : ContinuousOn l.chart (closure half) := hl.1.2.2.1
  have hbij : BijOn l.chart (closure half) (closure l.room) := hl.1.2.2.2.1
  obtain ⟨s₀, s₁, t₀', t₁', -, hen, hex, -⟩ :=
    N40_4Fin.cell_of_incident (c := a.translate 1) h.lf (proper_deck h.lf 1) (N77_1Fin.Lin.below h) hl
  obtain ⟨t₀, ht₀, t₁, ht₁, ht, -, -, hen', hex', hback⟩ := middle_times hb hpart hl hen hex (N77_5Second.entry_ne_exit hl.1)
  have hcr := (hpart.2.2.2.2.2.1 l hl).2.1
  have hin : ∀ t ∈ Icc t₀ t₁, pt (lineArc b.pos t) ∈ closure l.room := by
    intro t ht'
    have h1 : pt (lineArc b.pos t) ∈ (b.packedLine.between l.entry l.exit).trace := by
      rw [hen', hex', (between_eq hb ht₀ ht₁ ht).1]; exact ⟨_, ⟨t, ht', rfl⟩, rfl⟩
    rw [hcr] at h1; exact h1.2
  obtain ⟨χ, hχ⟩ := exists_trav hl.1 hb ht₀ ht₁ ht hen' hex' hin
  set Z := l.traversal b.packedLine with hZ
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hZc : ContinuousOn Z.run (Icc 0 1) := (N17_2Window.continuous_run Z).continuousOn
  have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := (closure_Ioo zero_ne_one).symm.subset
  have htime : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ Icc t₀ t₁ := fun u hu =>
    ⟨hχ.zero ▸ hχ.mono.monotoneOn m0 hu hu.1, hχ.one ▸ hχ.mono.monotoneOn hu m1 hu.2⟩
  have htime' : ∀ u ∈ Icc (0 : ℝ) 1, χ u ∈ Icc (0 : ℝ) 1 := fun u hu => Icc_subset_Icc ht₀.1 ht₁.2 (htime u hu)
  have hopen : ∀ u ∈ Ioo (0 : ℝ) 1, Z.run u ∈ closure half ∧ l.chart (Z.run u) = pt (lineArc b.pos (χ u)) := by
    intro u hu
    have h0 : value (Z.run u) ∈ closure H \ {0} := hχ.mem u hu
    have h1 : Z.run u ≠ pole := fun h2 => h0.2 (by show value (Z.run u) = 0; rw [h2]; rfl)
    have h2 : pt (value (Z.run u)) = Z.run u := N17_2Chart.pt_value h1
    have h3 : χ u ∈ Ioo (0 : ℝ) 1 := ⟨ht₀.1.trans_lt (hχ.zero ▸ hχ.mono m0 (Ioo_subset_Icc_self hu) hu.1),
      (hχ.one ▸ hχ.mono (Ioo_subset_Icc_self hu) m1 hu.2).trans_le ht₁.2⟩
    refine ⟨?_, ?_⟩
    · rw [← h2]; exact N4_5.pt_mem_closure_half (mem_clH.1 h0.1)
    · rw [← h2, hL.chart _ h0, lineArc_mid h3]
      exact congrArg (fun z => pt (pk z)) (hχ.lift u hu)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, Z.run u ∈ closure half := by
    intro u hu
    exact closure_minimal (s := Ioo (0 : ℝ) 1) (t := Z.run ⁻¹' closure half) (fun v hv => (hopen v hv).1)
      (isClosed_closure.preimage (N17_2Window.continuous_run Z)) (hcl hu)
  have hval : EqOn (fun u => l.chart (Z.run u)) (fun u => pt (lineArc b.pos (χ u))) (Icc 0 1) :=
    EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1) (fun u hu => (hopen u hu).2) (hcc.comp hZc hmem)
      (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hb).comp hχ.cont htime')) Ioo_subset_Icc_self hcl
  have z0 : pt 0 ∈ closure half := N29_7.zero_mem_closureHalf
  refine ⟨χ, hmem, htime', hχ.mono, hval, fun x hx hx' => ?_, ?_, ?_⟩
  · obtain ⟨_, ⟨t, ht', rfl⟩, e⟩ := hx'
    have h1 := hback t ht' (by rw [e]; exact hbij.mapsTo hx)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hχ.cont (by rw [hχ.zero, hχ.one]; exact h1)
    exact ⟨u, hu, hbij.injOn (hmem u hu) hx ((hval hu).trans e)⟩
  · refine hbij.injOn (hmem 0 m0) z0 ((hval m0).trans ?_)
    show pt (lineArc b.pos (χ 0)) = l.entry
    rw [hχ.zero, hen']
  · refine hbij.injOn (hmem 1 m1) N17_2Chart.pole_mem ((hval m1).trans ?_)
    show pt (lineArc b.pos (χ 1)) = l.exit
    rw [hχ.one, hex']

theorem Tra.simple (T : Tra l b X χ) (hb : ProperLine b.pos) : X.Simple := fun u hu v hv e =>
  T.mono.injOn hu hv (lineArc_injOn hb (T.time u hu) (T.time v hv) (OnePoint.coe_injective (by
    show pt _ = pt _
    rw [← T.val u hu, ← T.val v hv, e])))

theorem Tra.good (T : Tra l b X χ) (hb : ProperLine b.pos) : N5_3Fin.Good X :=
  ⟨T.simple hb, T.zero, T.one, by rintro _ ⟨u, hu, rfl⟩; exact T.mem u hu⟩

theorem Tra.arc (T : Tra l b X χ) {x : Sph} (hx : x ∈ X.trace) : l.chart x ∈ arcSet b.pos := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨_, ⟨χ u, T.time u hu, rfl⟩, (T.val u hu).symm⟩

/-- A log point on the line, in the packed sphere. -/
theorem arcSet_packed {f : ℝ → ℂ} {w : ℂ} : packed w ∈ arcSet f ↔ w ∈ range f := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
    have e' : lineArc f s = pk w := OnePoint.coe_injective e
    by_cases h : s ∈ Ioo (0 : ℝ) 1
    · rw [lineArc_mid h] at e'
      exact ⟨_, pk_injective e'⟩
    · exfalso
      have h1 : s = 0 ∨ s = 1 := by
        by_contra hn
        rw [not_or] at hn
        exact h ⟨lt_of_le_of_ne hs.1 (Ne.symm hn.1), lt_of_le_of_ne hs.2 hn.2⟩
      rcases h1 with rfl | rfl
      · rw [lineArc_zero] at e'
        exact N34_3.packed_ne_pt w (s := -1) (by norm_num) (by show pt (pk w) = _; rw [← e']; simp)
      · rw [lineArc_one] at e'
        exact N34_3.packed_ne_pt w (s := 1) (by norm_num) (by show pt (pk w) = _; rw [← e']; simp)
  · rintro ⟨t, rfl⟩
    refine ⟨_, ⟨N29_8Geo.il t, Ioo_subset_Icc_self (N29_8Geo.il_mem t), rfl⟩, ?_⟩
    rw [lineArc_mid (N29_8Geo.il_mem t), N29_8Geo.lt_il]; rfl

end IGBlueprint.E3.Msc
end
