import IGBlueprint.Lib.N79_1PosIds
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N50_2FinEjn
import IGBlueprint.Lib.N18_1FinChr

/-!
# Step 1a of 79.1: `IdentStep` from its parts

`agree`: a line which goes on together with a landing path `G` is an initial piece of `G`. `graph_of`: so `G` is a graph if there are
lines up to every level. `ident_of`: the null sets of the reference chord are null sets for the field of the strip (`FieldStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

/-- A common initial piece: the clocks are proportional. -/
theorem run_common {A G : Curve} {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (h : A.part 0 t = G.part 0 u)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : A.run (t * s) = G.run (u * s) := by
  rw [← N48_3Fin.part_run A ht hs, h, N48_3Fin.part_run G hu hs]

theorem part_of_run {A G : Curve} {t c : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc (0 : ℝ) t, A.run s = G.run (c * s)) :
    A.part 0 t = G.part 0 (c * t) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : t * s ∈ Icc (0 : ℝ) t := ⟨mul_nonneg ht hs.1, by nlinarith [hs.2]⟩
  have := h _ h1
  simp only [sub_zero, zero_add]
  rw [this]; congr 1; ring

/-- **Agreement.** A line which begins with `G` and goes on with `G` from each common point is an initial piece of `G`, if it never
meets the end of `G`. -/
theorem agree {A G : Curve} (hG : G.Simple) (h0 : Further A G 0 0)
    (hs : ∀ t u, 0 < t → 0 < u → Common A G t u → Further A G t u) (hend : G.finish ∉ A.trace) :
    ∃ c ∈ Ioo (0 : ℝ) 1, A = G.part 0 c := by
  obtain ⟨t₀, ht₀, u₀, hu₀, h₀⟩ := h0
  have ht0 : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.le, ht₀.2⟩
  have hu0 : u₀ ∈ Icc (0 : ℝ) 1 := ⟨hu₀.1.le, hu₀.2⟩
  set c := u₀ / t₀ with hc
  have hcp : 0 < c := div_pos hu₀.1 ht₀.1
  -- each longer common piece has the same ratio
  have ratio : ∀ t' ∈ Icc t₀ 1, ∀ u' ∈ Icc (0 : ℝ) 1, A.part 0 t' = G.part 0 u' → u' = c * t' := by
    intro t' ht' u' hu' h
    have htp : 0 < t' := ht₀.1.trans_le ht'.1
    have hq : t₀ / t' ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht0.1 htp.le, (div_le_one htp).2 ht'.1⟩
    have h1 := run_common ⟨htp.le, ht'.2⟩ hu' h hq
    rw [mul_div_cancel₀ _ htp.ne'] at h1
    have h2 := run_common ht0 hu0 h₀ (s := 1) ⟨zero_le_one, le_rfl⟩
    rw [mul_one, mul_one] at h2
    have h3 := hG hu0 ⟨mul_nonneg hu'.1 hq.1, (mul_le_mul hu'.2 hq.2 hq.1 zero_le_one).trans_eq (one_mul 1)⟩ (h2.symm.trans h1)
    have h4 := ht₀.1.ne'
    rw [hc, h3]; field_simp
  set S : Set ℝ := {t | t ∈ Icc t₀ 1 ∧ c * t ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) t, A.run s = G.run (c * s)} with hS
  have mk : ∀ t' ∈ Icc t₀ 1, ∀ u' ∈ Icc (0 : ℝ) 1, A.part 0 t' = G.part 0 u' → t' ∈ S := by
    intro t' ht' u' hu' h
    have htp : 0 < t' := ht₀.1.trans_le ht'.1
    have e := ratio t' ht' u' hu' h
    refine ⟨ht', e ▸ hu'.2, fun s hs' => ?_⟩
    have := run_common ⟨htp.le, ht'.2⟩ hu' h (s := s / t') ⟨div_nonneg hs'.1 htp.le, (div_le_one htp).2 hs'.2⟩
    rw [mul_div_cancel₀ _ htp.ne', e] at this
    rw [this]; congr 1; field_simp
  have hne : t₀ ∈ S := mk t₀ ⟨le_rfl, ht₀.2⟩ u₀ hu0 h₀
  have hbd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup S with hτ
  have hτ1 : τ ∈ Icc t₀ 1 := ⟨le_csSup hbd hne, csSup_le ⟨_, hne⟩ fun t ht => ht.1.2⟩
  have hτp : 0 < τ := ht₀.1.trans_le hτ1.1
  have hlt : ∀ s ∈ Ico (0 : ℝ) τ, A.run s = G.run (c * s) := by
    intro s hs'
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hne⟩ hs'.2
    exact ht.2.2 s ⟨hs'.1, hst.le⟩
  have hcτ : c * τ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hcp]
    exact csSup_le ⟨_, hne⟩ fun t ht => by rw [le_div_iff₀ hcp, mul_comm]; exact ht.2.1
  have hA := N17_2Window.continuous_run A
  have hGc := N17_2Window.continuous_run G
  have hτS : A.run τ = G.run (c * τ) := by
    have hcl : IsClosed {s : ℝ | A.run s = G.run (c * s)} := isClosed_eq hA (hGc.comp (continuous_const.mul continuous_id))
    have : τ ∈ closure (Ico (0 : ℝ) τ) := by rw [closure_Ico hτp.ne]; exact ⟨hτp.le, le_rfl⟩
    exact hcl.closure_subset_iff.2 (fun s hs' => hlt s hs') this
  have hall : ∀ s ∈ Icc (0 : ℝ) τ, A.run s = G.run (c * s) := fun s hs' => by
    rcases hs'.2.eq_or_lt with e | e
    · rw [e]; exact hτS
    · exact hlt s ⟨hs'.1, e⟩
  have hpart := part_of_run hτp.le hall
  have hcτ1 : c * τ < 1 := by
    refine lt_of_le_of_ne hcτ fun e => hend ⟨τ, ⟨hτp.le, hτ1.2⟩, ?_⟩
    rw [hτS, e]; rfl
  have hτe : τ = 1 := by
    by_contra hne1
    have hτlt : τ < 1 := lt_of_le_of_ne hτ1.2 hne1
    obtain ⟨t', ht', u', hu', h'⟩ := hs τ (c * τ) hτp (mul_pos hcp hτp) ⟨⟨hτp.le, hτlt⟩, ⟨(mul_pos hcp hτp).le, hcτ1⟩, hpart⟩
    have := le_csSup hbd (mk t' ⟨hτ1.1.trans ht'.1.le, ht'.2⟩ u' ⟨(mul_pos hcp hτp).le.trans hu'.1.le, hu'.2⟩ h')
    exact absurd ht'.1 (not_lt.2 this)
  rw [hτe, mul_one] at hcτ1 hpart
  refine ⟨c, ⟨hcp, hcτ1⟩, ?_⟩
  rw [← hpart, N1_1.part_zero_one]

/-- Points of the strip left of a level. -/
theorem isOpen_left (r : ℝ) : IsOpen (pt '' {z : ℂ | z.re < r}) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)

theorem mouth_re {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {w : ℂ}
    (h : w ∈ if j then mouth I m j η else band I m j η) : 0 ≤ w.re ∧ w.re < I.modulus := by
  cases j
  · exact ⟨h.1.1.le, h.1.2⟩
  · exact h.1

/-- Before its end a landing path is left of the outer edge. -/
theorem lands_run {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {G : Curve} (hM : 0 < I.modulus) (hG : Lands I m η j G)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : ∃ w : ℂ, G.run t = pt w ∧ 0 ≤ w.re ∧ w.re < I.modulus := by
  rcases ht.1.eq_or_lt with e | e
  · refine ⟨(if j then I.force else I.driver) * Complex.I, ?_, ?_, ?_⟩
    · rw [← e]; exact hG.1
    · simp
    · simpa using hM
  · obtain ⟨w, hw, hw'⟩ := hG.2.1 ⟨t, ⟨e, ht.2⟩, rfl⟩
    exact ⟨w, hw'.symm, mouth_re hw⟩

/-- **A landing path is a graph** if the lines up to every level are initial pieces of it. -/
theorem graph_of {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {G : Curve} {h : Fld I.window}
    (hM : 0 < I.modulus) (hS : G.Simple) (hG : Lands I m η j G)
    (hl : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ A, I.lineBefore p h j A ∧
      (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧ ∃ c ∈ Ioo (0 : ℝ) 1, A = G.part 0 c) :
    I.graphAt p h j G := by
  obtain ⟨y, hy, -⟩ := hG.2.2
  have hfin : G.finish ∈ I.oneEdge := ⟨_, by simp, hy.symm⟩
  -- a line which passes a given time of the path
  have long : ∀ t ∈ Ico (0 : ℝ) 1, ∃ A, I.follows p h j A ∧ ∃ c ∈ Ioo (0 : ℝ) 1, t < c ∧ A = G.part 0 c := by
    intro t ht
    have hcpt : IsCompact (G.run '' Icc 0 t) := isCompact_Icc.image (N17_2Window.continuous_run G)
    obtain ⟨n, hn⟩ := hcpt.elim_directed_cover (fun n : ℕ => pt '' {z : ℂ | z.re < I.modulus - 1 / ((n : ℝ) + 1)})
      (fun n => isOpen_left _) (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨w, hw, -, hw'⟩ := lands_run hM hG ⟨hs.1, hs.2.trans_lt ht.2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw')
        exact mem_iUnion.2 ⟨n, w, by show w.re < _; linarith, hw.symm⟩)
      (directed_of_isDirected_le fun a b hab => image_mono fun z (hz : z.re < _) => by
        have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := Nat.one_div_le_one_div hab
        show z.re < _; linarith)
    obtain ⟨w₀, hw₀, hw₀'⟩ := hn ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩
    have hpos : 1 / ((n : ℝ) + 1) < I.modulus := by
      obtain ⟨w, hw, h0, -⟩ := lands_run hM hG (t := 0) ⟨le_rfl, one_pos⟩
      have e : w₀ = w := OnePoint.coe_injective (hw₀'.trans hw)
      have : w₀.re < I.modulus - 1 / ((n : ℝ) + 1) := hw₀
      rw [e] at this; linarith
    obtain ⟨A, hA, ⟨w, hw, hw'⟩, c, hc, hAc⟩ := hl n hpos
    refine ⟨A, hA.2.2.2.2, c, hc, ?_, hAc⟩
    by_contra hct
    have hrun : A.finish = G.run c := by
      rw [hAc]; show (G.part 0 c).run 1 = _
      rw [N48_3Fin.part_run G ⟨hc.1.le, hc.2.le⟩ ⟨zero_le_one, le_rfl⟩, mul_one]
    obtain ⟨w₁, hw₁, hw₁'⟩ := hn ⟨c, ⟨hc.1.le, not_lt.1 hct⟩, rfl⟩
    have e : w₁ = w := OnePoint.coe_injective (hw₁'.trans (hrun.symm.trans hw))
    have : w₁.re < I.modulus - 1 / ((n : ℝ) + 1) := hw₁
    rw [e, hw'] at this
    exact lt_irrefl _ this
  -- times of the line and times of the path
  have run_eq : ∀ {A : Curve} {c t : ℝ}, c ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) c → A = G.part 0 c → A.run (t / c) = G.run t := by
    intro A c t hc ht e
    rw [e, N48_3Fin.part_run G ⟨hc.1.le, hc.2.le⟩ ⟨div_nonneg ht.1 hc.1.le, (div_le_one hc.1).2 ht.2⟩, mul_div_cancel₀ _ hc.1.ne']
  have part_eq : ∀ {A : Curve} {c a b : ℝ}, c ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → A = G.part 0 c →
      A.part a b = G.part (c * a) (c * b) := by
    intro A c a b hc ha hb e
    rw [e, N50_2Fin.TailE.part_part G ⟨hc.1.le, hc.2.le⟩ ha hb]
  refine ⟨hS, hG.1, hfin, ?_, ?_, ?_, ?_⟩
  · have : insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge} = {1} := by
      refine Subset.antisymm (insert_subset_iff.2 ⟨rfl, fun t ht => ?_⟩) (singleton_subset_iff.2 (mem_insert _ _))
      by_contra hne
      obtain ⟨w, hw, -, hw'⟩ := lands_run hM hG ⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩
      obtain ⟨z, hz, hz'⟩ := ht.2
      have e : z = w := OnePoint.coe_injective (hz'.trans hw)
      exact hw'.ne (e ▸ hz)
    show sInf (insert (1 : ℝ) {t ∈ unitInterval | G.run t ∈ I.oneEdge}) = 1
    rw [this, csInf_singleton]
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with e | e
    · exact Or.inr (by rw [e]; exact hfin)
    · obtain ⟨w, hw, h0, h1⟩ := lands_run hM hG ⟨ht.1, e⟩
      rcases h0.eq_or_lt with e0 | e0
      · exact Or.inl (Or.inr ⟨w, e0.symm, hw.symm⟩)
      · exact Or.inl (Or.inl ⟨w, ⟨e0, h1⟩, hw.symm⟩)
  · intro t ht hst
    obtain ⟨A, hA, c, hc, htc, e⟩ := long t ⟨ht.1.le, ht.2⟩
    obtain ⟨x, z, δ, ζ, ε, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hA.1 (t / c)
      ⟨div_pos ht.1 hc.1, (div_lt_one hc.1).2 htc⟩ (by rw [run_eq hc ⟨ht.1.le, htc.le⟩ e]; exact hst)
    have hb0 : 0 < b := h8.trans (h9.trans h10)
    refine ⟨x, z, δ, ζ, ε, c * a, c * b, h1, h2, h3, h4, h5, h6, h7, mul_pos hc.1 h8, ?_, ?_, ?_, ?_⟩
    · rwa [mul_comm, ← lt_div_iff₀ hc.1]
    · rwa [mul_comm, ← div_lt_iff₀ hc.1]
    · nlinarith [hc.1, hc.2]
    · rw [← part_eq hc ⟨h8.le, (h9.trans (h10.trans h11)).le⟩ ⟨hb0.le, h11.le⟩ e]; exact h12
  · intro t ht hst
    obtain ⟨A, hA, c, hc, htc, e⟩ := long t ht
    obtain ⟨x, ε, y', a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hA.2 (t / c)
      ⟨div_nonneg ht.1 hc.1.le, (div_lt_one hc.1).2 htc⟩ (by rw [run_eq hc ⟨ht.1, htc.le⟩ e]; exact hst)
    have hb0 : 0 < b := (div_nonneg ht.1 hc.1.le).trans_lt h6
    have ha : a ∈ Icc (0 : ℝ) 1 := by
      rcases h4 with ⟨-, ha, -⟩ | ⟨ha, hat, -⟩
      · rw [ha]; exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨ha.le, (hat.trans (h6.trans h7)).le⟩
    refine ⟨x, ε, y', c * a, c * b, h1, h2, h3, ?_, h5, ?_, ?_, ?_⟩
    · rcases h4 with ⟨ht0, ha, hy'⟩ | ⟨ha, hat, hy'⟩
      · exact Or.inl ⟨(div_eq_zero_iff.1 ht0).resolve_right hc.1.ne', by rw [ha, mul_zero], hy'⟩
      · exact Or.inr ⟨mul_pos hc.1 ha, by rwa [mul_comm, ← lt_div_iff₀ hc.1], hy'⟩
    · rwa [mul_comm, ← div_lt_iff₀ hc.1]
    · nlinarith [hc.1, hc.2]
    · rw [← part_eq hc ha ⟨hb0.le, h7.le⟩ e]; exact h8

/-- **Transfer of null sets.** What the field of the reference chord has almost surely in the window, the field of the strip has too. -/
theorem ae_strip (hTu : TubeStep) (hF : FieldStep) {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} (hp : p.good)
    (hI : I.marked) (hs : I.separated) (hm : I.outer.matched p) (hη : 0 < η) (hR : RibbonFits I m η) {j : Bool} {T : Tube}
    (hT : T.fits p I m η j) {N : Set (Fld (bandWin I m η j))} (hN : MeasurableSet N)
    (h : ∀ᵐ x ∂paired p.q T.word, T.read p (bandWin I m η j) x.2 ∈ N) :
    ∀ᵐ h ∂I.gaussian p, stripRead p I j (bandWin I m η j) h ∈ N := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  choose U hU using hTu p I m η hp hI hs hm hη hR
  set V : Bool → Tube := Function.update U j T with hV
  have hVj : V j = T := Function.update_self ..
  have hVf : ∀ i, (V i).fits p I m η i := fun i => by
    by_cases e : i = j
    · subst e; rw [hVj]; exact hT
    · rw [hV, Function.update_of_ne e]; exact hU i
  have hprob : ∀ i, IsProbabilityMeasure (paired p.q (V i).word) := fun i => N18_1Fin.isProb_paired hp.1.1 (hVf i).2.2.2.1.1
  have := hprob false
  have := hprob true
  obtain ⟨C, hC⟩ := hF p hp I.outer hI.1 hm I.modulus I.modulus |I.driver| η m hM le_rfl hη
  obtain ⟨-, hC⟩ := hC I hI hs rfl ⟨le_rfl, le_rfl⟩ le_rfl hR V hVf
  have hnull : paired p.q T.word {x | T.read p (bandWin I m η j) x.2 ∈ Nᶜ} = 0 := ae_iff.1 h
  rw [ae_iff]
  cases j
  · refine (hC (Prod.fst ⁻¹' Nᶜ) (measurable_fst hN.compl)).2 ?_
    have e : tubesRead p I m η V ⁻¹' (Prod.fst ⁻¹' Nᶜ) =
        {x | (V false).read p (bandWin I m η false) x.2 ∈ Nᶜ} ×ˢ univ := by
      ext x; simp only [mem_prod, mem_univ, and_true]; rfl
    show (Measure.prod _ _) _ = 0
    rw [e, Measure.prod_prod, hVj, hnull, zero_mul]
  · refine (hC (Prod.snd ⁻¹' Nᶜ) (measurable_snd hN.compl)).2 ?_
    have e : tubesRead p I m η V ⁻¹' (Prod.snd ⁻¹' Nᶜ) =
        univ ×ˢ {x | (V true).read p (bandWin I m η true) x.2 ∈ Nᶜ} := by
      ext x; simp only [mem_prod, mem_univ, true_and]; rfl
    show (Measure.prod _ _) _ = 0
    rw [e, Measure.prod_prod, hVj, hnull, mul_zero]

/-- **`IdentStep` from its parts.** -/
theorem ident_of (hTu : TubeStep) (hF : FieldStep) (hCo : CodeStep) (hSt : StartStep) (hIn : InsideStep) (hOp : OpeningStep) :
    IdentStep := by
  intro p I m η hp hI hs hm hL hη hR j T hT
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨⟨F, hcode⟩, hsim, hmeas⟩ := hCo p I m η hp hI hs hm hη hR j T hT
  refine ⟨F ⁻¹' {A | Lands I m η j A}, hcode.1 hmeas, hcode.2.mono fun x hx => by
    show Lands I m η j (F _) ↔ _; rw [hx], ?_⟩
  have hsim' : ∀ᵐ h ∂I.gaussian p, (F (stripRead p I j (bandWin I m η j) h)).Simple :=
    ae_strip hTu hF hp hI hs hm hη hR hT (hcode.1 N4_5I.measurableSet_simple) (by
      filter_upwards [hsim, hcode.2] with x h1 h2
      show (F _).Simple
      rw [h2]; exact h1)
  have hlines : ∀ᵐ h ∂I.gaussian p, ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ A, I.lineBefore p h j A ∧
      ∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : 1 / ((n : ℝ) + 1) < I.modulus
    · filter_upwards [hL j n hn] with h hh _
      obtain ⟨A, hA, hA', -⟩ := hh
      exact ⟨A, hA, hA'⟩
    · exact .of_forall fun h h' => absurd h' hn
  filter_upwards [hsim', hlines, hSt p I m η hp hI hs hm hη hR j T hT F hcode, hIn p I m η hp hI hs hm hη hR j T hT F hcode,
    hOp p I m η hp hI hs hm hη hR j T hT F hcode] with h h1 h2 h3 h4 h5 hE
  have hE' : Lands I m η j (F (stripRead p I j (bandWin I m η j) h)) := hE
  refine ⟨_, hE', graph_of hM h1 hE' fun n hn => ?_⟩
  obtain ⟨A, hA, hA'⟩ := h2 n hn
  refine ⟨A, hA, hA', agree h1 (h3 A hA) (fun t u ht hu hc => ?_) ?_⟩
  · rcases hA.2.2.2.1 ⟨t, ⟨ht.le, hc.1.2.le⟩, rfl⟩ with hx | hx
    · exact h4 A hA t u ht hu hc hx
    · exact h5 A hA t u ht hu hc hx
  · obtain ⟨y, hy, -⟩ := hE'.2.2
    intro hmem
    rcases hA.2.2.2.1 hmem with ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
    · have e : w = _ := OnePoint.coe_injective (hw'.trans hy)
      have := hw.2; rw [e] at this; simp at this
    · have e : w = _ := OnePoint.coe_injective (hw'.trans hy)
      have : w.re = 0 := hw
      rw [e] at this; simp at this; exact hM.ne' this

end IGBlueprint.Lib.N79_1Pos
