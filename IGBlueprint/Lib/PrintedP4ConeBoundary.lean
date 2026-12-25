import IGBlueprint.Lib.PrintedP4CleanPair
import IGBlueprint.Lib.PrintedP4CoveredBeforeCut
import IGBlueprint.Lib.PrintedP4CleanCone
import IGBlueprint.Lib.PrintedP4NoRetrace
import IGBlueprint.Lib.PrintedR4ACross
import IGBlueprint.Lib.N19_2Geo

/-!
Theorem 1.9 of Imaginary Geometry IV with the cone point inside the half plane and the second line from
the real line: the line from the cone point and the line from the real line stay together for as long as
both go on once one runs on the other, and neither runs back along itself.

Before the cone point is cut off, touches of the real line included, this rests on the covering of the
line from the real line by ordinary lines (`CoveredBeforeCut`).  On a stretch of the continued line off
the real line it rests on the covering which `GoesOn` gives, and, for no running back, on the statement
that the covering lines retrace nothing (`OffGraphNoRetrace`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.ConeBdry

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.PrintedIV IGBlueprint.PrintedIV.Shared

/-! ### Passages which are not constant on any stretch -/

/-- `a` is constant on no stretch of `J`. -/
def NC (a : Passage) (J : Set ℝ) : Prop :=
  ∀ x y, x < y → Icc x y ⊆ J → ¬ ∀ q ∈ Icc x y, a.pos q = a.pos x

theorem NC.mono {a : Passage} {J K : Set ℝ} (h : NC a J) (hK : K ⊆ J) : NC a K :=
  fun x y hxy hsub => h x y hxy (hsub.trans hK)

theorem nc_of_arcs {a : Passage} (ha : Arcs a) : NC a a.I := by
  intro x y hxy hsub hc
  obtain ⟨d, hd, -, -, hinj, -⟩ := ha x (hsub ⟨le_rfl, hxy.le⟩)
  have h1 : x < min y (x + d) := lt_min hxy (by linarith)
  have h2 := hc (min y (x + d)) ⟨h1.le, min_le_left _ _⟩
  have := hinj (show min y (x + d) ∈ Icc (x - d) (x + d) from
    ⟨by linarith, min_le_right _ _⟩) (show x ∈ Icc (x - d) (x + d) from
    ⟨by linarith, by linarith⟩) h2
  linarith

theorem nc_of_noRetrace {a : Passage} (ha : NoRetrace a) : NC a a.I := by
  intro x y hxy hsub hc
  have hm : x < (x + y) / 2 := by linarith
  have hm' : (x + y) / 2 < y := by linarith
  refine ha ((x + y) / 2) y hm' ((Icc_subset_Icc hm.le le_rfl).trans hsub) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨x, ⟨hsub ⟨le_rfl, hxy.le⟩, hm⟩, (hc q ⟨hm.le.trans hq.1, hq.2⟩).symm⟩

theorem raw_not_const {a : Passage} {s u : ℝ} (h : s < u) (hn : NC a (Icc s u))
    (hc : ContinuousOn a.pos (Icc s u)) (x y : unitInterval) (hxy : x < y) :
    ¬ ∀ z ∈ Icc x y, raw a s u h.le hc z = raw a s u h.le hc x := by
  intro hcon
  have hus : 0 < u - s := by linarith
  have hxy' : (x : ℝ) < y := hxy
  refine hn (s + (u - s) * (x : ℝ)) (s + (u - s) * (y : ℝ))
    (by nlinarith) (Icc_subset_Icc (affine_mem h.le x).1 (affine_mem h.le y).2) fun q hq => ?_
  have h1 : (x : ℝ) ≤ (q - s) / (u - s) := by
    rw [le_div_iff₀ hus]; linarith [hq.1]
  have h2 : (q - s) / (u - s) ≤ y := by
    rw [div_le_iff₀ hus]; linarith [hq.2]
  have hz : (q - s) / (u - s) ∈ Icc (0 : ℝ) 1 := ⟨x.2.1.trans h1, h2.trans y.2.2⟩
  have h3 := hcon ⟨_, hz⟩ ⟨h1, h2⟩
  have h4 : s + (u - s) * ((q - s) / (u - s)) = q := by
    field_simp
    ring
  have h5 : a.pos (s + (u - s) * ((q - s) / (u - s))) = a.pos (s + (u - s) * (x : ℝ)) :=
    OnePoint.coe_injective h3
  rwa [h4] at h5

/-- Equal pieces of two passages which are continuous and nowhere constant there are matching
stretches. -/
theorem match_of_piece {a b : Passage} {s t u v : ℝ} (hsu : s < u) (htv : t < v)
    (hac : ContinuousOn a.pos (Icc s u)) (hbc : ContinuousOn b.pos (Icc t v))
    (hna : NC a (Icc s u)) (hnb : NC b (Icc t v))
    (h : a.piece s u = b.piece t v) : Match a b s t u v := by
  rw [piece_eq_raw a s u hsu.le hac, piece_eq_raw b t v htv.le hbc] at h
  have h0 : matchCost (raw a s u hsu.le hac) (raw b t v htv.le hbc) = 0 := by
    rw [← IGBlueprint.Lib.CurveBorel.fd_ofRaw, h, IGBlueprint.Lib.CurveBorel.fd_ofRaw]
    exact IGBlueprint.Lib.CurveBorel.matchCost_self _
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost h0
    (raw_not_const hsu hna hac) (raw_not_const htv hnb hbc)
  have hus : 0 < u - s := by linarith
  have hvt : 0 < v - t := by linarith
  set pr : ℝ → unitInterval := fun x => projIcc (0 : ℝ) 1 zero_le_one ((x - s) / (u - s)) with hpr
  have hmem : ∀ x ∈ Icc s u, (x - s) / (u - s) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) hus.le, (div_le_one hus).2 (by linarith [hx.2])⟩
  have hprv : ∀ x ∈ Icc s u, (pr x : ℝ) = (x - s) / (u - s) := fun x hx => by
    simp only [hpr, projIcc_of_mem zero_le_one (hmem x hx)]
  have hprs : pr s = ⊥ := by
    apply Subtype.ext
    rw [hprv s (left_mem_Icc.2 hsu.le)]
    simp
  have hpru : pr u = ⊤ := by
    apply Subtype.ext
    rw [hprv u (right_mem_Icc.2 hsu.le), div_self hus.ne']
    rfl
  refine ⟨hsu, fun x => t + (v - t) * (φ (pr x) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : pr x < pr y := by
      change (pr x : ℝ) < (pr y : ℝ)
      rw [hprv x hx, hprv y hy]
      exact div_lt_div_of_pos_right (by linarith) hus
    have h2 : (φ (pr x) : ℝ) < (φ (pr y) : ℝ) := φ.strictMono h1
    have := mul_lt_mul_of_pos_left h2 hvt
    show t + (v - t) * (φ (pr x) : ℝ) < t + (v - t) * (φ (pr y) : ℝ)
    linarith
  · have : Continuous pr := continuous_projIcc.comp (by fun_prop)
    exact (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (φ.continuous.comp this)))).continuousOn
  · show t + (v - t) * (φ (pr s) : ℝ) = t
    rw [hprs, φ.map_bot]
    change t + (v - t) * (0 : ℝ) = t
    ring
  · show t + (v - t) * (φ (pr u) : ℝ) = v
    rw [hpru, φ.map_top]
    change t + (v - t) * (1 : ℝ) = v
    ring
  · intro x hx
    have := hφ (pr x)
    have h' : b.pos (t + (v - t) * (φ (pr x) : ℝ)) = a.pos (s + (u - s) * (pr x : ℝ)) :=
      OnePoint.coe_injective this
    have h4 : s + (u - s) * (pr x : ℝ) = x := by
      rw [hprv x hx]
      field_simp
      ring
    rw [h4] at h'
    exact h'

/-! ### Matching stretches -/

/-- A continuous increasing map of a stretch has a continuous increasing inverse. -/
theorem exists_inverse {s u : ℝ} (hsu : s ≤ u) {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ (Icc s u))
    (hc : ContinuousOn ψ (Icc s u)) :
    ∃ χ : ℝ → ℝ, StrictMonoOn χ (Icc (ψ s) (ψ u)) ∧ ContinuousOn χ (Icc (ψ s) (ψ u)) ∧
      MapsTo χ (Icc (ψ s) (ψ u)) (Icc s u) ∧ (∀ x ∈ Icc s u, χ (ψ x) = x) ∧
      ∀ y ∈ Icc (ψ s) (ψ u), ψ (χ y) = y := by
  have hsurj : SurjOn ψ (Icc s u) (Icc (ψ s) (ψ u)) := intermediate_value_Icc hsu hc
  set χ : ℝ → ℝ := Function.invFunOn ψ (Icc s u) with hχ
  have hmem : ∀ y ∈ Icc (ψ s) (ψ u), χ y ∈ Icc s u := fun y hy =>
    Function.invFunOn_mem (hsurj hy)
  have heq : ∀ y ∈ Icc (ψ s) (ψ u), ψ (χ y) = y := fun y hy =>
    Function.invFunOn_eq (hsurj hy)
  have hmaps : MapsTo ψ (Icc s u) (Icc (ψ s) (ψ u)) := fun x hx =>
    ⟨hm.monotoneOn (left_mem_Icc.2 hsu) hx hx.1, hm.monotoneOn hx (right_mem_Icc.2 hsu) hx.2⟩
  have hinv : ∀ x ∈ Icc s u, χ (ψ x) = x := fun x hx =>
    hm.injOn (hmem _ (hmaps hx)) hx (heq _ (hmaps hx))
  refine ⟨χ, ?_, ?_, hmem, hinv, heq⟩
  · intro y hy y' hy' hlt
    by_contra hcon
    have := hm.monotoneOn (hmem y' hy') (hmem y hy) (not_lt.1 hcon)
    rw [heq y hy, heq y' hy'] at this
    exact absurd this (not_le.2 hlt)
  · rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨ψ '' (Icc s u ∩ F),
      ((isCompact_Icc.inter_right hF).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨χ y, ⟨hmem y h2, h1⟩, heq y h2⟩, h2⟩
    · rintro ⟨⟨x, ⟨hx, hxF⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show χ (ψ x) ∈ F
      rwa [hinv x hx]

theorem Match.symm {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) :
    Match b a t s v u := by
  obtain ⟨hsu, ψ, hm, hc, rfl, rfl, he⟩ := h
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := exists_inverse hsu.le hm hc
  refine ⟨hm (left_mem_Icc.2 hsu.le) (right_mem_Icc.2 hsu.le) hsu, χ, h1, h2,
    h4 s (left_mem_Icc.2 hsu.le), h4 u (right_mem_Icc.2 hsu.le), fun y hy => ?_⟩
  have h6 := he (h3 hy)
  simp only [Function.comp_apply] at h6 ⊢
  rw [h5 y hy] at h6
  exact h6.symm

theorem Match.mapsTo {a b : Passage} {s t u v : ℝ} {ψ : ℝ → ℝ} (hsu : s ≤ u)
    (hm : StrictMonoOn ψ (Icc s u)) (hs : ψ s = t) (hu : ψ u = v) :
    MapsTo ψ (Icc s u) (Icc t v) := fun x hx => by
  subst hs hu
  exact ⟨hm.monotoneOn (left_mem_Icc.2 hsu) hx hx.1, hm.monotoneOn hx (right_mem_Icc.2 hsu) hx.2⟩

theorem Match.trans {a b c : Passage} {s t w u v x : ℝ} (h : Match a b s t u v)
    (h' : Match b c t w v x) : Match a c s w u x := by
  obtain ⟨hsu, ψ, hm, hc, hs, hu, he⟩ := h
  obtain ⟨-, φ, hm', hc', ht, hv, he'⟩ := h'
  have hmaps := Match.mapsTo (a := a) (b := b) hsu.le hm hs hu
  refine ⟨hsu, φ ∘ ψ, hm'.comp hm hmaps, hc'.comp hc hmaps, ?_, ?_, fun y hy => ?_⟩
  · rw [Function.comp_apply, hs, ht]
  · rw [Function.comp_apply, hu, hv]
  · have h1 := he' (hmaps hy)
    have h2 := he hy
    simp only [Function.comp_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- A matching restricts to a shorter stretch on the second side. -/
theorem match_right {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) {y : ℝ}
    (hty : t < y) (hyv : y ≤ v) : ∃ x, s < x ∧ x ≤ u ∧ Match a b s t x y := by
  obtain ⟨x, hx, h1⟩ := match_left (Match.symm h) hty hyv
  exact ⟨x, (Match.symm h1).1, hx, Match.symm h1⟩

theorem image_subset_of_match {a b : Passage} {s t u v : ℝ} (h : Match a b s t u v) :
    b.pos '' Icc t v ⊆ a.pos '' Icc s u := by
  obtain ⟨htv, χ, hm, -, hs, hu, he⟩ := Match.symm h
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨χ y, Match.mapsTo (a := b) (b := a) htv.le hm hs hu hy, he hy⟩

theorem tendsto_right {s u x : ℝ} {ψ : ℝ → ℝ} (hm : StrictMonoOn ψ (Icc s u))
    (hc : ContinuousOn ψ (Icc s u)) (hsx : s ≤ x) (hxu : x < u) :
    Tendsto ψ (𝓝[>] x) (𝓝[>] (ψ x)) := by
  have hx : x ∈ Icc s u := ⟨hsx, hxu.le⟩
  have h1 : Icc s u ∈ 𝓝[>] x := mem_of_superset (Ioo_mem_nhdsGT hxu)
    fun y hy => ⟨hsx.trans hy.1.le, hy.2.le⟩
  refine tendsto_nhdsWithin_iff.2 ⟨(hc x hx).mono_left (nhdsWithin_le_iff.2 h1), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hxu] with y hy
  exact hm hx ⟨hsx.trans hy.1.le, hy.2.le⟩ hy.1

/-! ### From the covering lines to the covered line -/

/-- Every compact stretch of `b` which lies in `G` runs, forwards, along one of the passages `C i`. -/
def Covers (C : ℕ → Passage) (b : Passage) (G : Set ℂ) : Prop :=
  ∀ s t, s < t → Icc s t ⊆ b.I → (∀ q ∈ Icc s t, b.pos q ∈ G) →
    ∃ i e f, Icc e f ⊆ (C i).I ∧ Match b (C i) s e t f

section Transfer

variable {a b : Passage} {G : Set ℂ} {C : ℕ → Passage}

/-- The step at one shared time: a short stretch of `b` beyond it is shared, or all of `a` up to `S`
is. -/
theorem shared_step (ha : Arcs a) (haI : a.I.OrdConnected) (hC : ∀ i, Arcs (C i))
    (hCI : ∀ i, (C i).I.OrdConnected)
    (hcl : ∀ i, NoLeaving univ a (C i) ∧ NoLeaving univ (C i) a) (hcov : Covers C b G)
    {s t S t₀ t₁ : ℝ} (hs : s ∈ a.I) (hst : a.pos s = b.pos t)
    (hrun : RunsOn a b s t ∨ RunsOn b a t s) (hS : S ∈ a.I) (hsS : s < S) (h0t : t₀ ≤ t)
    (ht1 : t < t₁) (hsub : Icc t₀ t₁ ⊆ b.I) (hG : ∀ q ∈ Icc t₀ t₁, b.pos q ∈ G)
    (hend : t₀ < t ∨ ∀ q ∈ b.I, t ≤ q) :
    (∃ τ, t < τ ∧ τ ≤ t₁ ∧ Match a b s t S τ) ∨ ∃ σ ∈ Ioc s S, Match a b s t σ t₁ := by
  have h01 : t₀ < t₁ := lt_of_le_of_lt h0t ht1
  obtain ⟨i, e, f, hef, hmbC⟩ := hcov t₀ t₁ h01 hsub hG
  obtain ⟨-, ψ, hm, hc, he0, hf1, heq⟩ := hmbC
  have htm : t ∈ Icc t₀ t₁ := ⟨h0t, ht1.le⟩
  obtain ⟨χ, χm, χc, χmaps, χinv, χeq⟩ := exists_inverse h01.le hm hc
  rw [he0, hf1] at χm χc χmaps χeq
  have hmaps := Match.mapsTo (a := b) (b := C i) h01.le hm he0 hf1
  set s' := ψ t with hs'
  have hs'm : s' ∈ Icc e f := hmaps htm
  have hs'f : s' < f := hf1 ▸ hm htm (right_mem_Icc.2 h01.le) ht1
  have hs'I : s' ∈ (C i).I := hef hs'm
  have hfI : f ∈ (C i).I := hef ⟨hs'm.1.trans hs'm.2, le_rfl⟩
  have hχs : χ s' = t := χinv t htm
  have hχf : χ f = t₁ := hf1 ▸ χinv t₁ (right_mem_Icc.2 h01.le)
  have hCpos : ∀ w ∈ Icc e f, (C i).pos w = b.pos (χ w) := fun w hw => by
    have h1 := heq (χmaps hw)
    simp only [Function.comp_apply] at h1
    rwa [χeq w hw] at h1
  have hpos : a.pos s = (C i).pos s' := by
    rw [hCpos s' hs'm, hχs, hst]
  have hruns : RunsOn a (C i) s s' ∨ RunsOn (C i) a s' s := by
    rcases hrun with hrun | hrun
    · refine Or.inl fun d hd => ?_
      have htend : Tendsto χ (𝓝[>] s') (𝓝[>] t) := hχs ▸ tendsto_right χm χc hs'm.1 hs'f
      have h1 := htend.eventually (hrun d hd)
      filter_upwards [h1, Ioo_mem_nhdsGT hs'f] with w hw hwm
      rw [hCpos w ⟨hs'm.1.trans hwm.1.le, hwm.2.le⟩]
      exact hw
    · refine Or.inr fun d' hd' => ?_
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc t htm) d' hd'
      set d := min (δ / 2) (min (t₁ - t) (if t₀ < t then t - t₀ else 1)) with hd
      have hd0 : 0 < d := by
        refine lt_min (by linarith) (lt_min (by linarith) ?_)
        split_ifs with h
        · linarith
        · exact one_pos
      filter_upwards [hrun d hd0] with w hw
      obtain ⟨q, ⟨hqI, hq⟩, hqw⟩ := hw
      have hd1 : d ≤ δ / 2 := min_le_left _ _
      have hd2 : d ≤ t₁ - t := (min_le_right _ _).trans (min_le_left _ _)
      have hqm : q ∈ Icc t₀ t₁ := by
        refine ⟨?_, by linarith [hq.2]⟩
        rcases hend with hlt | hmin
        · have hd3 : d ≤ t - t₀ := by
            refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
            rw [if_pos hlt]
          linarith [hq.1]
        · exact h0t.trans (hmin q hqI)
      have hdist : dist q t < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hq.1, hq.2]
      have h2 := hcont hqm hdist
      rw [← hs', Real.dist_eq, abs_lt] at h2
      refine ⟨ψ q, ⟨hef (hmaps hqm), by linarith [h2.1], by linarith [h2.2]⟩, ?_⟩
      have h3 := heq hqm
      simp only [Function.comp_apply] at h3
      rw [h3, hqw]
  have hac : ∀ x y, x ∈ a.I → y ∈ a.I → ContinuousOn a.pos (Icc x y) := fun x y hx hy =>
    (arcs_continuousOn ha).mono (haI.out hx hy)
  have key : (∃ τ, s' < τ ∧ τ ∈ (C i).I ∧ Match a (C i) s s' S τ) ∨
      ∃ σ ∈ Ioc s S, Match a (C i) s s' σ f := by
    rcases hruns with hr | hr
    · rcases (hcl i).1 s hs s' hs'I hpos hr S hS hsS (fun _ _ => mem_univ _) f hfI hs'f with
        ⟨T', hT', hsT, h⟩ | ⟨S', hS', h⟩
      · exact Or.inl ⟨T', hsT, hT',
          match_of_piece' ha (hC i) hsS hsT (haI.out hs hS) ((hCI i).out hs'I hT') h⟩
      · exact Or.inr ⟨S', hS', match_of_piece' ha (hC i) hS'.1 hs'f
          (haI.out hs (haI.out hs hS ⟨hS'.1.le, hS'.2⟩)) ((hCI i).out hs'I hfI) h⟩
    · rcases (hcl i).2 s' hs'I s hs hpos.symm hr f hfI hs'f (fun _ _ => mem_univ _) S hS hsS with
        ⟨T', hT', hsT, h⟩ | ⟨S', hS', h⟩
      · have h1 := Match.symm (match_of_piece' (hC i) ha hs'f hsT ((hCI i).out hs'I hfI)
          (haI.out hs hT') h)
        rcases le_or_gt T' S with hle | hgt
        · exact Or.inr ⟨T', ⟨hsT, hle⟩, h1⟩
        · obtain ⟨y, hy, h2⟩ := match_left h1 hsS hgt.le
          exact Or.inl ⟨y, (Match.symm h2).1, (hCI i).out hs'I hfI ⟨(Match.symm h2).1.le, hy⟩, h2⟩
      · have h1 := Match.symm (match_of_piece' (hC i) ha hS'.1 hsS
          ((hCI i).out hs'I ((hCI i).out hs'I hfI ⟨hS'.1.le, hS'.2⟩)) (haI.out hs hS) h)
        exact Or.inl ⟨S', hS'.1, (hCI i).out hs'I hfI ⟨hS'.1.le, hS'.2⟩, h1⟩
  -- back from the covering line to `b`
  have hback : ∀ τ, s' < τ → τ ≤ f → Match (C i) b s' t τ (χ τ) := by
    intro τ h1 h2
    have hsub' : Icc s' τ ⊆ Icc e f := Icc_subset_Icc hs'm.1 h2
    refine ⟨h1, χ, χm.mono hsub', χc.mono hsub', hχs, rfl, fun w hw => ?_⟩
    exact (hCpos w (hsub' hw)).symm
  rcases key with ⟨τ, h1, h2, h3⟩ | ⟨σ, hσ, h3⟩
  · rcases le_or_gt τ f with hle | hgt
    · have h4 := Match.trans h3 (hback τ h1 hle)
      refine Or.inl ⟨χ τ, ?_, ?_, h4⟩
      · exact (Match.symm (hback τ h1 hle)).1
      · exact (χmaps ⟨hs'm.1.trans h1.le, hle⟩).2
    · obtain ⟨x, hx1, hx2, h4⟩ := match_right h3 hs'f hgt.le
      have h5 := Match.trans h4 (hback f hs'f le_rfl)
      rw [hχf] at h5
      exact Or.inr ⟨x, ⟨hx1, hx2⟩, h5⟩
  · have h5 := Match.trans h3 (hback f hs'f le_rfl)
    rw [hχf] at h5
    exact Or.inr ⟨σ, hσ, h5⟩

/-- Whichever of the two runs on the other, all of one of the two given stretches is shared. -/
theorem shared_all (hG : IsOpen G) (ha : Arcs a) (haI : a.I.OrdConnected)
    (haG : ∀ q ∈ a.I, a.pos q ∈ G) (hbI : b.I.OrdConnected) (hbc : ContinuousOn b.pos b.I)
    (hC : ∀ i, Arcs (C i)) (hCI : ∀ i, (C i).I.OrdConnected)
    (hcl : ∀ i, NoLeaving univ a (C i) ∧ NoLeaving univ (C i) a) (hcov : Covers C b G)
    {s t S T : ℝ} (hs : s ∈ a.I) (ht : t ∈ b.I) (hst : a.pos s = b.pos t)
    (hrun : RunsOn a b s t ∨ RunsOn b a t s) (hS : S ∈ a.I) (hsS : s < S) (hT : T ∈ b.I)
    (htT : t < T) :
    (∃ τ ∈ b.I, t < τ ∧ Match a b s t S τ) ∨ ∃ σ ∈ Ioc s S, Match a b s t σ T := by
  set K := a.pos '' Icc s S with hK
  have hKG : K ⊆ G := by
    rintro _ ⟨q, hq, rfl⟩
    exact haG q (haI.out hs hS hq)
  have hKc : IsClosed K :=
    (isCompact_Icc.image_of_continuousOn
      ((arcs_continuousOn ha).mono (haI.out hs hS))).isClosed
  set E := {τ ∈ Icc t T | ∀ q ∈ Icc t τ, b.pos q ∈ K} with hE
  have htE : t ∈ E := by
    refine ⟨⟨le_rfl, htT.le⟩, fun q hq => ?_⟩
    rw [le_antisymm hq.2 hq.1, ← hst]
    exact ⟨s, ⟨le_rfl, hsS.le⟩, rfl⟩
  have hbdd : BddAbove E := ⟨T, fun τ hτ => hτ.1.2⟩
  set M := sSup E with hM
  have htM : t ≤ M := le_csSup hbdd htE
  have hMT : M ≤ T := csSup_le ⟨t, htE⟩ fun τ hτ => hτ.1.2
  have hbIcc : Icc t T ⊆ b.I := hbI.out ht hT
  have hlt : ∀ q, t ≤ q → q < M → b.pos q ∈ K := by
    intro q h1 h2
    obtain ⟨τ, hτ, h3⟩ := exists_lt_of_lt_csSup ⟨t, htE⟩ h2
    exact hτ.2 q ⟨h1, h3.le⟩
  have hbM : b.pos M ∈ K := by
    rcases htM.eq_or_lt with h | h
    · rw [← h, ← hst]
      exact ⟨s, ⟨le_rfl, hsS.le⟩, rfl⟩
    have hcl' : IsClosed (Icc t T ∩ b.pos ⁻¹' K) :=
      (hbc.mono hbIcc).preimage_isClosed_of_isClosed isClosed_Icc hKc
    have h1 : closure (Ico t M) ⊆ Icc t T ∩ b.pos ⁻¹' K :=
      closure_minimal (fun q hq => ⟨⟨hq.1, hq.2.le.trans hMT⟩, hlt q hq.1 hq.2⟩) hcl'
    rw [closure_Ico h.ne] at h1
    exact (h1 ⟨htM, le_rfl⟩).2
  have hKM : ∀ q ∈ Icc t M, b.pos q ∈ K := fun q hq => by
    rcases hq.2.lt_or_eq with h | h
    · exact hlt q hq.1 h
    · rw [h]; exact hbM
  have hMI : M ∈ b.I := hbIcc ⟨htM, hMT⟩
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ q ∈ b.I, |q - M| < δ → b.pos q ∈ G := by
    have h1 := (hbc M hMI).preimage_mem_nhdsWithin (hG.mem_nhds (hKG hbM))
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨δ, hδ, fun q hq hqd => h2 ⟨by rwa [Metric.mem_ball, Real.dist_eq], hq⟩⟩
  obtain ⟨t₁, ht1, ht1T, ht1G, ht1M⟩ : ∃ t₁, t < t₁ ∧ t₁ ≤ T ∧
      (∀ q ∈ Icc t t₁, b.pos q ∈ G) ∧ (t₁ ≤ M → t₁ = T) := by
    rcases hMT.lt_or_eq with h | h
    · refine ⟨min T (M + δ / 2), lt_min htT (by linarith), min_le_left _ _, fun q hq => ?_,
        fun hle => ?_⟩
      · rcases le_or_gt q M with hqM | hqM
        · exact hKG (hKM q ⟨hq.1, hqM⟩)
        · refine hnear q (hbIcc ⟨hq.1, hq.2.trans (min_le_left _ _)⟩) ?_
          rw [abs_lt]
          constructor <;> linarith [hq.2.trans (min_le_right T (M + δ / 2))]
      · exact absurd hle (not_le.2 (lt_min h (by linarith)))
    · exact ⟨T, htT, le_rfl, fun q hq => hKG (hKM q (h ▸ hq)), fun _ => rfl⟩
  obtain ⟨t₀, h0t, ht0I, ht0G, hend⟩ : ∃ t₀, t₀ ≤ t ∧ t₀ ∈ b.I ∧
      (∀ q ∈ Icc t₀ t, b.pos q ∈ G) ∧ (t₀ < t ∨ ∀ q ∈ b.I, t ≤ q) := by
    have htG : b.pos t ∈ G := hst ▸ haG s hs
    by_cases hmin : ∀ q ∈ b.I, t ≤ q
    · refine ⟨t, le_rfl, ht, fun q hq => ?_, Or.inr hmin⟩
      rwa [le_antisymm hq.2 hq.1]
    · push Not at hmin
      obtain ⟨q₀, hq₀, hq₀t⟩ := hmin
      have h1 := (hbc t ht).preimage_mem_nhdsWithin (hG.mem_nhds htG)
      obtain ⟨ε, hε, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
      have hlt' : max q₀ (t - ε / 2) < t := max_lt hq₀t (by linarith)
      have hsub' : Icc (max q₀ (t - ε / 2)) t ⊆ b.I :=
        (Icc_subset_Icc (le_max_left _ _) le_rfl).trans (hbI.out hq₀ ht)
      refine ⟨_, hlt'.le, hsub' ⟨le_rfl, hlt'.le⟩, fun q hq => h2 ⟨?_, hsub' hq⟩, Or.inl hlt'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right q₀ (t - ε / 2)).trans hq.1, hq.2]
  have hsub01 : Icc t₀ t₁ ⊆ b.I := hbI.out ht0I (hbIcc ⟨ht1.le, ht1T⟩)
  have hG01 : ∀ q ∈ Icc t₀ t₁, b.pos q ∈ G := fun q hq => by
    rcases le_total q t with h | h
    · exact ht0G q ⟨hq.1, h⟩
    · exact ht1G q ⟨h, hq.2⟩
  rcases shared_step ha haI hC hCI hcl hcov hs hst hrun hS hsS h0t ht1 hsub01 hG01 hend with
    ⟨τ, h1, h2, h3⟩ | ⟨σ, hσ, h3⟩
  · exact Or.inl ⟨τ, hbIcc ⟨h1.le, h2.trans ht1T⟩, h1, h3⟩
  · have h4 : t₁ ∈ E := by
      refine ⟨⟨ht1.le, ht1T⟩, fun q hq => ?_⟩
      obtain ⟨r, hr, hrq⟩ := image_subset_of_match h3 ⟨q, hq, rfl⟩
      exact ⟨r, ⟨hr.1, hr.2.trans hσ.2⟩, hrq⟩
    have h5 : t₁ = T := ht1M (le_csSup hbdd h4)
    exact Or.inr ⟨σ, hσ, h5 ▸ h3⟩

/-- **No side change passes from the covering lines to the covered line.** -/
theorem noLeaving_of_covers (hG : IsOpen G) (ha : Arcs a) (haI : a.I.OrdConnected)
    (haG : ∀ q ∈ a.I, a.pos q ∈ G) (hbI : b.I.OrdConnected) (hbc : ContinuousOn b.pos b.I)
    (hC : ∀ i, Arcs (C i)) (hCI : ∀ i, (C i).I.OrdConnected)
    (hcl : ∀ i, NoLeaving univ a (C i) ∧ NoLeaving univ (C i) a) (hcov : Covers C b G) :
    NoLeaving univ a b ∧ NoLeaving univ b a := by
  have hac : ∀ x y, x ∈ a.I → y ∈ a.I → ContinuousOn a.pos (Icc x y) := fun x y hx hy =>
    (arcs_continuousOn ha).mono (haI.out hx hy)
  have hbc' : ∀ x y, x ∈ b.I → y ∈ b.I → ContinuousOn b.pos (Icc x y) := fun x y hx hy =>
    hbc.mono (hbI.out hx hy)
  constructor
  · intro s hs t ht hst hrun S hS hsS _ T hT htT
    rcases shared_all hG ha haI haG hbI hbc hC hCI hcl hcov hs ht hst (Or.inl hrun) hS hsS hT htT
      with ⟨τ, hτ, h1, h2⟩ | ⟨σ, hσ, h2⟩
    · exact Or.inl ⟨τ, hτ, h1, (piece_of_match' (hac s S hs hS) (hbc' t τ ht hτ) h2).2⟩
    · exact Or.inr ⟨σ, hσ, (piece_of_match' (hac s σ hs (haI.out hs hS ⟨hσ.1.le, hσ.2⟩))
        (hbc' t T ht hT) h2).2⟩
  · intro t ht s hs hst hrun T hT htT _ S hS hsS
    rcases shared_all hG ha haI haG hbI hbc hC hCI hcl hcov hs ht hst.symm (Or.inr hrun) hS hsS hT
      htT with ⟨τ, hτ, h1, h2⟩ | ⟨σ, hσ, h2⟩
    · rcases le_or_gt τ T with hle | hgt
      · exact Or.inr ⟨τ, ⟨h1, hle⟩,
          ((piece_of_match' (hac s S hs hS) (hbc' t τ ht hτ) h2).2).symm⟩
      · obtain ⟨x, hx1, hx2, h3⟩ := match_right h2 htT hgt.le
        have hxI : x ∈ a.I := haI.out hs hS ⟨hx1.le, hx2⟩
        exact Or.inl ⟨x, hxI, hx1, ((piece_of_match' (hac s x hs hxI) (hbc' t T ht hT) h3).2).symm⟩
    · have hσI : σ ∈ a.I := haI.out hs hS ⟨hσ.1.le, hσ.2⟩
      exact Or.inl ⟨σ, hσI, hσ.1, ((piece_of_match' (hac s σ hs hσI) (hbc' t T ht hT) h2).2).symm⟩

end Transfer

/-! ### No running back off the real line -/

/-- A passage all of whose compact stretches are pieces of passages with local arcs is nowhere
constant. -/
theorem nc_of_pieces {b : Passage} {C : ℕ → Passage} (hbc : ContinuousOn b.pos b.I)
    (hC : ∀ i, Arcs (C i)) (hCI : ∀ i, (C i).I.OrdConnected)
    (hcov : ∀ s t, s < t → Icc s t ⊆ b.I →
      ∃ i e f, e < f ∧ Icc e f ⊆ (C i).I ∧ b.piece s t = (C i).piece e f) :
    NC b b.I := by
  intro x y hxy hsub hcon
  obtain ⟨i, e, f, hef, hsubC, hp⟩ := hcov x y hxy hsub
  have hbc' := hbc.mono hsub
  have hcc := (arcs_continuousOn (hC i)).mono hsubC
  rw [piece_eq_raw b x y hxy.le hbc', piece_eq_raw (C i) e f hef.le hcc] at hp
  have h1 := congrArg Curve.trace hp
  rw [IGBlueprint.Lib.N19_2.trace_ofRaw, IGBlueprint.Lib.N19_2.trace_ofRaw] at h1
  refine nc_of_arcs (hC i) e f hef hsubC fun q hq => ?_
  have hfe : 0 < f - e := by linarith
  have key : ∀ q ∈ Icc e f, (C i).pos q = b.pos x := by
    intro q hq
    have hz : (q - e) / (f - e) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hq.1]) hfe.le, (div_le_one hfe).2 (by linarith [hq.2])⟩
    have h2 : raw (C i) e f hef.le hcc ⟨_, hz⟩ ∈ range (raw b x y hxy.le hbc') := by
      rw [h1]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := h2
    have h3 : b.pos (x + (y - x) * (w : ℝ)) = (C i).pos (e + (f - e) * ((q - e) / (f - e))) :=
      OnePoint.coe_injective hw
    have h4 : e + (f - e) * ((q - e) / (f - e)) = q := by
      field_simp
      ring
    rw [h4] at h3
    rw [← h3]
    exact hcon _ (affine_mem hxy.le w)
  rw [key q hq, key e ⟨le_rfl, hef.le⟩]

/-- **No running back passes from the covering lines to a line covered everywhere.** -/
theorem noRetrace_of_covers {b : Passage} {C : ℕ → Passage} (hbI : b.I.OrdConnected)
    (hbc : ContinuousOn b.pos b.I) (hnb : NC b b.I) (hC : ∀ i, Arcs (C i))
    (hCI : ∀ i, (C i).I.OrdConnected) (hret : ∀ i, NoRetrace (C i))
    (hcov : ∀ s t, s < t → Icc s t ⊆ b.I → ∃ i e f, Icc e f ⊆ (C i).I ∧ Match b (C i) s e t f) :
    NoRetrace b := by
  intro s₁ s₂ h12 hsub hcon
  set m := sInf (b.I ∩ Iio s₁) with hm
  set D : Set ℝ := insert m (range ((↑) : ℚ → ℝ)) with hD
  have hDc : D.Countable := (countable_range _).insert _
  haveI : Countable D := hDc.to_subtype
  let F : D × D → Set ℝ := fun d =>
    if Icc (d.1 : ℝ) d.2 ⊆ b.I ∧ (d.2 : ℝ) < s₁ then
      Icc s₁ s₂ ∩ b.pos ⁻¹' (b.pos '' Icc (d.1 : ℝ) d.2) else ∅
  have hFc : ∀ d, IsClosed (F d) := by
    intro d
    simp only [F]
    split_ifs with h
    · exact (hbc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc
        (isCompact_Icc.image_of_continuousOn (hbc.mono h.1)).isClosed
    · exact isClosed_empty
  have hcover : ∀ r ∈ Icc s₁ s₂, ∃ d, r ∈ F d := by
    intro r hr
    obtain ⟨w, ⟨hwI, hw⟩, hwr⟩ := hcon ⟨r, hr, rfl⟩
    have hs1I : s₁ ∈ b.I := hsub ⟨le_rfl, h12.le⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w < s₁ from hw)
    obtain ⟨p, hpD, hpw, hpI⟩ : ∃ p ∈ D, p ≤ w ∧ p ∈ b.I := by
      by_cases h : ∀ y ∈ b.I, w ≤ y
      · have h1 : IsLeast (b.I ∩ Iio s₁) w := ⟨⟨hwI, hw⟩, fun y hy => h y hy.1⟩
        exact ⟨m, mem_insert _ _, (h1.csInf_eq).le, by rw [hm, h1.csInf_eq]; exact hwI⟩
      · push Not at h
        obtain ⟨y, hy, hyw⟩ := h
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hyw
        exact ⟨p, mem_insert_of_mem _ ⟨p, rfl⟩, hp2.le, hbI.out hy hwI ⟨hp1.le, hp2.le⟩⟩
    have hqI : (q : ℝ) ∈ b.I := hbI.out hwI hs1I ⟨hq1.le, hq2.le⟩
    refine ⟨(⟨p, hpD⟩, ⟨q, mem_insert_of_mem _ ⟨q, rfl⟩⟩), ?_⟩
    have h1 : Icc p (q : ℝ) ⊆ b.I ∧ (q : ℝ) < s₁ := ⟨hbI.out hpI hqI, hq2⟩
    simp only [F, if_pos h1]
    exact ⟨hr, w, ⟨hpw, hq1.le⟩, hwr⟩
  obtain ⟨d, x, y, hxy, hW⟩ : ∃ d, ∃ x y : ℝ, x < y ∧ Icc x y ⊆ F d := by
    let F' : D × D → Set ℝ := fun d => F d ∪ (Ioo s₁ s₂)ᶜ
    have h1 : ∀ d, IsClosed (F' d) := fun d => (hFc d).union isOpen_Ioo.isClosed_compl
    have h2 : ⋃ d, F' d = univ := by
      refine eq_univ_of_forall fun r => ?_
      by_cases h : r ∈ Ioo s₁ s₂
      · obtain ⟨d, hd⟩ := hcover r (Ioo_subset_Icc_self h)
        exact mem_iUnion.2 ⟨d, Or.inl hd⟩
      · have hne : Nonempty (D × D) := ⟨(⟨m, mem_insert _ _⟩, ⟨m, mem_insert _ _⟩)⟩
        exact mem_iUnion.2 ⟨Classical.choice hne, Or.inr h⟩
    have h3 := dense_iUnion_interior_of_closed h1 h2
    obtain ⟨r, hr, hr'⟩ := h3.inter_open_nonempty (Ioo s₁ s₂) isOpen_Ioo (nonempty_Ioo.2 h12)
    obtain ⟨d, hd⟩ := mem_iUnion.1 hr'
    have h4 : Ioo s₁ s₂ ∩ interior (F' d) ∈ 𝓝 r :=
      (isOpen_Ioo.inter isOpen_interior).mem_nhds ⟨hr, hd⟩
    obtain ⟨l, u, hlu, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1 h4
    refine ⟨d, (l + r) / 2, (r + u) / 2, by linarith [hlu.1, hlu.2], fun w hw => ?_⟩
    have h6 := h5 (show w ∈ Ioo l u from
      ⟨by linarith [hw.1, hlu.1], by linarith [hw.2, hlu.2]⟩)
    exact (interior_subset h6.2).resolve_right (not_not_intro h6.1)
  have hcond : Icc (d.1 : ℝ) d.2 ⊆ b.I ∧ (d.2 : ℝ) < s₁ := by
    by_contra h
    have := hW ⟨le_rfl, hxy.le⟩
    simp only [F, if_neg h] at this
    exact this
  have hW' : ∀ r ∈ Icc x y, r ∈ Icc s₁ s₂ ∧ b.pos r ∈ b.pos '' Icc (d.1 : ℝ) d.2 := by
    intro r hr
    have := hW hr
    simp only [F, if_pos hcond] at this
    exact this
  set p : ℝ := (d.1 : ℝ) with hp
  set q : ℝ := (d.2 : ℝ) with hq
  have hxs : s₁ ≤ x := (hW' x ⟨le_rfl, hxy.le⟩).1.1
  have hys : y ≤ s₂ := (hW' y ⟨hxy.le, le_rfl⟩).1.2
  have hpq : p ≤ q := by
    obtain ⟨w, hw, -⟩ := (hW' x ⟨le_rfl, hxy.le⟩).2
    exact hw.1.trans hw.2
  have hqx : q < x := lt_of_lt_of_le hcond.2 hxs
  have hpy : p < y := lt_of_le_of_lt hpq (hqx.trans hxy)
  have hpyI : Icc p y ⊆ b.I :=
    hbI.out (hcond.1 ⟨le_rfl, hpq⟩) (hsub ⟨hxs.trans hxy.le, hys⟩)
  obtain ⟨i, e, f, hef, hmt⟩ := hcov p y hpy hpyI
  obtain ⟨-, ψ, ψm, ψc, hψp, hψy, heq⟩ := hmt
  have hmaps := Match.mapsTo (a := b) (b := C i) hpy.le ψm hψp hψy
  have hqm : q ∈ Icc p y := ⟨hpq, (hqx.trans hxy).le⟩
  have hxm : x ∈ Icc p y := ⟨hpq.trans hqx.le, hxy.le⟩
  have hym : y ∈ Icc p y := ⟨hpy.le, le_rfl⟩
  have hψxy : ψ x < ψ y := ψm hxm hym hxy
  refine hret i (ψ x) (ψ y) hψxy (((hCI i).out (hef (hmaps hxm)) (hef (hmaps hym)))) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hvm : v ∈ Icc e f := ⟨(hmaps hxm).1.trans hv.1, hv.2.trans (hmaps hym).2⟩
  have hsurj : SurjOn ψ (Icc x y) (Icc (ψ x) (ψ y)) :=
    intermediate_value_Icc hxy.le (ψc.mono (Icc_subset_Icc hxm.1 le_rfl))
  obtain ⟨r, hr, hrv⟩ := hsurj hv
  have hrm : r ∈ Icc p y := ⟨hxm.1.trans hr.1, hr.2⟩
  obtain ⟨w, hw, hwr⟩ := (hW' r hr).2
  have hwm : w ∈ Icc p y := ⟨hw.1, hw.2.trans hqm.2⟩
  refine ⟨ψ w, ⟨hef (hmaps hwm), ψm hwm hxm (lt_of_le_of_lt hw.2 hqx)⟩, ?_⟩
  have h1 := heq hwm
  have h2 := heq hrm
  simp only [Function.comp_apply] at h1 h2
  rw [h1, hwr, ← h2, hrv]

/-! ### The hull of a traced set -/

/-- A bounded set fills at most one hull. -/
theorem filling_unique {K₁ K₂ A : Set ℂ} (hA : Bornology.IsBounded A) (hK₁ : K₁ ⊆ QuantumZipper.H)
    (hK₂ : K₂ ⊆ QuantumZipper.H) (h₁ : InteractingSLE.IsFilling K₁ A)
    (h₂ : InteractingSLE.IsFilling K₂ A) : K₁ = K₂ := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  set R' := max R 0 with hR'
  have hR0 : 0 ≤ R' := le_max_right _ _
  have hAR : ∀ w ∈ A, ‖w‖ ≤ R' := fun w hw =>
    (mem_closedBall_zero_iff.1 (hR hw)).trans (le_max_left _ _)
  set U : Set ℂ := {w | R' < w.im} ∪ {w | 0 < w.im ∧ R' < w.re} ∪ {w | 0 < w.im ∧ w.re < -R'}
    with hU
  have hUpc : IsPreconnected U := by
    have c1 : Convex ℝ {w : ℂ | R' < w.im} := convex_halfSpace_im_gt R'
    have c2 : Convex ℝ {w : ℂ | 0 < w.im ∧ R' < w.re} :=
      (convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt R')
    have c3 : Convex ℝ {w : ℂ | 0 < w.im ∧ w.re < -R'} :=
      (convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_lt (-R'))
    refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ c1.isPreconnected c2.isPreconnected)
      c3.isPreconnected
    · refine ⟨⟨-(R' + 1), R' + 1⟩, Or.inl ?_, ?_, ?_⟩
      · show R' < R' + 1
        linarith
      · show 0 < R' + 1
        linarith
      · show -(R' + 1) < -R'
        linarith
    · refine ⟨⟨R' + 1, R' + 1⟩, ?_, ?_, ?_⟩
      · show R' < R' + 1
        linarith
      · show 0 < R' + 1
        linarith
      · show R' < R' + 1
        linarith
  have hUsub : U ⊆ QuantumZipper.H \ A := by
    intro w hw
    have him : 0 < w.im := by
      rcases hw with (h | h) | h
      · exact lt_of_le_of_lt hR0 h
      · exact h.1
      · exact h.1
    refine ⟨him, fun hwA => ?_⟩
    have h0 := hAR w hwA
    rcases hw with (h | h) | h
    · have h' : R' < w.im := h
      linarith [(le_abs_self w.im).trans (Complex.abs_im_le_norm w)]
    · linarith [h.2, (le_abs_self w.re).trans (Complex.abs_re_le_norm w)]
    · linarith [h.2, (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)]
  have hmeet : ∀ S : Set ℂ, S ⊆ QuantumZipper.H → ¬ Bornology.IsBounded S → (S ∩ U).Nonempty := by
    intro S hS hSb
    by_contra hne
    refine hSb ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R' + R')).subset fun w hw => ?_)
    have hwU : w ∉ U := fun h => hne ⟨w, hw, h⟩
    have him : 0 < w.im := hS hw
    have h1 : w.im ≤ R' := not_lt.1 fun h => hwU (Or.inl (Or.inl h))
    have h2 : w.re ≤ R' := not_lt.1 fun h => hwU (Or.inl (Or.inr ⟨him, h⟩))
    have h3 : -R' ≤ w.re := not_lt.1 fun h => hwU (Or.inr ⟨him, h⟩)
    refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans ?_)
    exact add_le_add (abs_le.2 ⟨h3, h2⟩) (by rw [abs_of_pos him]; exact h1)
  have key : ∀ {K : Set ℂ}, InteractingSLE.IsFilling K A →
      ∀ u ∈ U, QuantumZipper.H \ K = connectedComponentIn (QuantumZipper.H \ A) u := by
    intro K hK u hu
    obtain ⟨⟨z, -, hz⟩, hub⟩ := hK
    obtain ⟨v, hv, hvU⟩ := hmeet (QuantumZipper.H \ K) diff_subset hub
    rw [← hz] at hv ⊢
    rw [connectedComponentIn_eq hv]
    exact (connectedComponentIn_eq (hUpc.subset_connectedComponentIn hvU hUsub hu)).symm ▸ rfl
  have hne : U.Nonempty := by
    refine ⟨⟨0, R' + 1⟩, Or.inl (Or.inl ?_)⟩
    show R' < R' + 1
    linarith
  obtain ⟨u, hu⟩ := hne
  have h := (key h₁ u hu).trans (key h₂ u hu).symm
  have back : ∀ K : Set ℂ, K ⊆ QuantumZipper.H → QuantumZipper.H \ (QuantumZipper.H \ K) = K :=
    fun K hK => diff_diff_cancel_left hK
  rw [← back K₁ hK₁, ← back K₂ hK₂, h]

/-- Two times of a continuous driving function whose hulls are filled by one bounded set are
equal. -/
theorem time_eq_of_filling {W : ℝ → ℝ} (hW : Continuous W) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {A : Set ℂ} (hA : Bornology.IsBounded A)
    (h₁ : InteractingSLE.IsFilling (QuantumZipper.fwdHull W s) A)
    (h₂ : InteractingSLE.IsFilling (QuantumZipper.fwdHull W t) A) : s = t := by
  have h := filling_unique hA (fun z hz => hz.1) (fun z hz => hz.1) h₁ h₂
  have e1 := InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW hs
  have e2 := InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq hW ht
  have e3 : (2 : ℝ) * s = 2 * t := by
    rw [← e1, ← e2]
    congr 1
    exact Subtype.ext h
  linarith

/-! ### The line from the cone point, moved to the origin -/

/-- What is used of the line from the cone point and of the field with the cone point moved to `0`. -/
theorem moved_data {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (m : ℂ → ℝ)
    (hm : Harmonic (points hWin) m) (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin m))
    (γ : Ω → Ray) (hγ : RaySample (.proper hWin m) (.flow k α β) P z θ h γ) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => m (w + z))
    p.good ∧ moved.fits p ∧ (0 : ℂ) ∈ points V ∧
      HasLawOn P (fun x => moveField V z 0 (h x)) moved.law ∧
      RaySample moved p P 0 θ (fun x => moveField V z 0 (h x)) γ := by
  intro p V moved
  have hz : z ∈ points hWin := hγ.1
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits p := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have hmaps : MapsTo (fun w : ℂ => w + z) (points V) (points hWin) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hw
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz)
  set h' : Ω → Fld V := fun x => moveField V z 0 (h x) with hh'
  have hmeas : Measurable (moveField (U := hWin) V z 0) :=
    IGBlueprint.Lib.N25_1.measurable_moveField z 0 hmaps
  have hlaw' : HasLawOn P h' moved.law := by
    refine ⟨hmeas.comp_aemeasurable hlaw.1, ?_⟩
    have h1 : moved.law = gffLaw V (fun w => m (w + z)) := by
      unfold Background.law
      exact ite_eq_right hU.2.2.2.1
    have h2 : P.map h' = (P.map h).map (moveField (U := hWin) V z 0) :=
      (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlaw.1).symm
    have h3 := IGBlueprint.Lib.N28_2Fin.moveField_law (U := hWin) (z := z) (c := 0)
      (m := m) IGBlueprint.Lib.N6_4Fin.greenian_hWin
      (fun x hx => (hm x hx).1.continuousAt.continuousWithinAt)
    refine (h2.trans ?_).trans h1.symm
    rw [hlaw.2]
    refine h3.trans ?_
    congr 1
    funext w
    exact add_zero _
  have hVV : ∀ w ∈ points V, w + 0 ∈ points V := fun w hw => by rwa [add_zero]
  have hmove : ∀ (c : ℝ) (g : Fld hWin),
      moveField V 0 c (moveField V z 0 g) = moveField V z c g := by
    intro c g
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    have hbk : IGBlueprint.Lib.N28_2Fin.bk 0 hVV φ = φ := by
      refine DFunLike.ext _ _ fun y => ?_
      rw [IGBlueprint.Lib.N28_2Fin.bk_apply, sub_zero]
    rw [IGBlueprint.Lib.N28_2Fin.moveField_apply hVV, hbk,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hmaps,
      IGBlueprint.Lib.N28_2Fin.moveField_apply hmaps, zero_mul, add_zero]
  have hsample : RaySample moved p P 0 θ h' γ := by
    refine ⟨h0, hγ.2.1, ?_⟩
    have h3 := hγ.2.2
    dsimp only at h3
    rw [ite_eq_right (show (Background.proper hWin m).U ≠ ⊤ from
      IGBlueprint.Lib.N25_6Fin.hWin_ne_top)] at h3
    have key : ∀ W : Window, W = V →
        HasLawOn P (fun x => (γ x, moveField W 0 (θ * p.σ) (h' x)))
          (IGBlueprint.maximal p W (fun w => m (w + 0 + z) + θ * p.σ)) := by
      intro W hW
      subst hW
      have e1 : (fun x => (γ x, moveField V 0 (θ * p.σ) (h' x))) =
          fun x => (γ x, moveField V z (θ * p.σ) (h x)) :=
        funext fun x => by rw [hmove]
      have e2 : (fun w : ℂ => m (w + 0 + z) + θ * p.σ) =
          fun w => m (w + z) + θ * p.σ :=
        funext fun w => by rw [add_zero]
      rw [e1, e2]
      exact h3
    dsimp only
    rw [ite_eq_right (show moved.U ≠ ⊤ from hU.2.2.2.1)]
    exact key _ (IGBlueprint.Lib.N25_6Fin.around_zero V)
  exact ⟨IGBlueprint.Lib.N28_3.flow_good k α β hk hα, hfit, h0, hlaw', hsample⟩

/-- The line from the cone point, centred there, is made of local arcs, retraces nothing and lies in
the half plane moved by `-z`. -/
theorem cone_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k α β θ : ℝ) (z : ℂ)
    (hk : flowing k) (m : ℂ → ℝ) (hp : (Seed.flow k α β).good)
    (hfit : (Background.proper (around hWin z) (fun w => m (w + z))).fits (Seed.flow k α β))
    (h : Ω → Fld (around hWin z)) (γ : Ω → Ray)
    (hs : RaySample (.proper (around hWin z) (fun w => m (w + z))) (.flow k α β) P 0 θ h γ) :
    ∀ᵐ x ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ x) (Seed.flow k α β) θ
      Arcs a ∧ a.I.OrdConnected ∧ NoRetrace a ∧ ∀ r ∈ a.I, 0 < (a.pos r + z).im := by
  filter_upwards [IGBlueprint.Lib.N28_2Fin.ae_fine IGBlueprint.Lib.N22_1Fin.n22_1_of
    IGBlueprint.Lib.N23_1Fin.n23_1 hp hk.2 hfit hs,
    IGBlueprint.PrintedIV.Domain.noRetrace_ray hp hk.2 hfit P 0 θ 0 h γ hs] with x hx hr
  have hpath := IGBlueprint.Lib.N28_2Fin.Fine.isPath (p := Seed.flow k α β) (θ := θ) (j := 0) hx
  refine ⟨hpath.2, hpath.1, hr, fun r hr' => ?_⟩
  obtain ⟨n, h1, -, h2⟩ := hx.at_live hr'
  have h3 := hx.walks.inside n r h1
  rw [← h2 r le_rfl] at h3
  have h5 := IGBlueprint.Lib.N28_2Fin.Fine.pos_eq (p := Seed.flow k α β) (θ := θ) (j := 0) hx hr'
  rw [add_zero] at h5
  have h6 : (Passage.fromRay (around hWin z) 0 (γ x) (Seed.flow k α β) θ).pos r =
      IGBlueprint.Lib.N25_6Fin.posAt (around (around hWin z) 0) (γ x) r := h5
  rw [h6]
  have h4 : points (around (around hWin z) 0) = points (around hWin z) := by
    rw [IGBlueprint.Lib.N25_6Fin.around_zero]
  exact IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (h4 ▸ h3)

end IGBlueprint.PrintedIV.ConeBdry

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N28_4 IGBlueprint.PrintedIV.Shared IGBlueprint.PrintedIV.ConeBdry

/-- An ordinary line off the cone point retraces no stretch of its past. -/
def OffGraphNoRetrace : Prop :=
  ∀ (b : Background) (p : Seed) (u : ℂ) (v : ℝ), p.good → p.q < 4 → b.fits p →
    (0 : ℂ) ∈ points b.U → Complex.exp u ∈ points b.U →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U),
      HasLawOn P h b.law → ∀ᵐ x ∂P, NoRetrace (offGraph b p u v (h x)).passage

/-- **Theorem 1.9, the line from a cone point inside and a line from the real line**, at all times
before the cone point is cut off, touches of the real line included, from the covering of the line
from the real line. -/
theorem theorem_1_9_cone_boundary_before_cut_of_cover {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k α β x θ θ' : ℝ) (z : ℂ) (hk : flowing k)
    (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (hη : SingularLine k α β b x θ z P h η ζ)
    (hcovered : CoveredBeforeCut k α β b x θ z P h η ζ) :
    ∀ᵐ ω ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ'
      ∀ B : Passage, B.I = {q | 0 < q ∧ ENNReal.ofReal q < ζ ω} →
        (∀ q ∈ B.I, B.pos q = η ω q.toNNReal - z) →
        CleanPair a B := by
  obtain ⟨hgood, hfit, h0, hlaw', hsample⟩ := moved_data P k α β θ' z hk hα _
    (harmonic_mirrorMean hb α β hz) h hlaw γ hγ
  obtain ⟨u, hu, hcov⟩ := hcovered
  obtain ⟨h', W, VL, VR, hT, hmeas, hae, hX⟩ := hη
  have hC : ∀ᵐ ω ∂P, ∀ i,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ'
      let C := (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).passage
      Arcs C ∧ NoLeaving univ a C ∧ NoLeaving univ C a := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_offGraph_line _ (Seed.flow k α β) (u i) (θ * chi k) hgood hk.2 hfit (hu i)
        (fun ω => moveField (around hWin z) z 0 (h ω)) hlaw',
      cone_off_noLeaving _ (Seed.flow k α β) (u i) (θ * chi k) hgood hk.2 hfit h0 (hu i)
        (fun ω => moveField (around hWin z) z 0 (h ω)) θ' γ hlaw' hsample] with ω h1 h2
    exact ⟨h1.2, h2.1, h2.2⟩
  filter_upwards [hC, hcov, hae,
    cone_line P k α β θ' z hk _ hgood hfit _ γ hsample] with ω hCω hcovω hη' hA
  intro a B hBI hBpos
  obtain ⟨haArcs, haI, haR, haG⟩ := hA
  obtain ⟨L, -, -, hLexp, hLcov⟩ := hcovω
  set C : ℕ → Passage := fun i =>
    (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
      (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).passage with hCdef
  have hCI : ∀ i, (C i).I.OrdConnected := fun i => ordConnected_Ioi
  have hbI : B.I.OrdConnected := by
    rw [hBI]
    exact ⟨fun p hp q hq r hr => ⟨lt_of_lt_of_le hp.1 hr.1,
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) hq.2⟩⟩
  have hηc : ContinuousOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} := by
    first
    | exact hη'.2.2.1
    | exact ((hη'.2.2.1.mono fun t (ht : (t : ℝ≥0∞) < ζ ω) => le_of_lt ht).add
        (continuousOn_const (c := (x : ℂ)))).congr fun t _ => (sub_add_cancel _ _).symm
  have hbc : ContinuousOn B.pos B.I := by
    refine ContinuousOn.congr (f := fun q => η ω q.toNNReal - z) ?_ fun q hq => hBpos q hq
    refine (hηc.comp continuous_real_toNNReal.continuousOn fun q hq => ?_).sub continuousOn_const
    rw [hBI] at hq
    exact hq.2
  -- no running back, by the capacity of the hull
  have hret : NoRetrace B := by
    intro s₁ s₂ h12 hsub hcon
    have h1I : s₁ ∈ B.I := hsub ⟨le_rfl, h12.le⟩
    have h2I : s₂ ∈ B.I := hsub ⟨h12.le, le_rfl⟩
    have h1' := hBI ▸ h1I
    have h2' := hBI ▸ h2I
    obtain ⟨T, hT1, hT2⟩ := exists_between h2'.2
    have hTtop : T ≠ ⊤ := ne_top_of_lt hT2
    set T' : ℝ≥0 := T.toNNReal with hT'
    have hTc : (T' : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTtop
    have hs2T : s₂.toNNReal < T' := by
      rw [← ENNReal.coe_lt_coe, hTc]
      exact hT1
    have hs12 : s₁.toNNReal ≤ s₂.toNNReal := Real.toNNReal_le_toNNReal h12.le
    set w : ℝ → ℝ := fun s => W (min s.toNNReal T') ω with hw
    have hwc : Continuous w := by
      refine (hη'.1.2.2.2.1.comp_continuous (continuous_real_toNNReal.min continuous_const)
        fun s => ?_)
      show ((min s.toNNReal T' : ℝ≥0) : ℝ≥0∞) < ζ ω
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (hTc ▸ hT2)
    have hhull : ∀ t : ℝ≥0, t < T' →
        QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω) t = QuantumZipper.fwdHull w t := by
      intro t ht
      refine InteractingSLE.ZhanGT4.A34.fwdHull_congr_of_lt (T₀ := (T' : ℝ)) t.2
        (NNReal.coe_lt_coe.2 ht) fun r hr => ?_
      have : r.toNNReal ≤ T' := Real.toNNReal_le_iff_le_coe.2 hr.2.le
      simp only [hw, min_eq_left this]
    set A := (fun s => η ω s - (x : ℂ)) '' Icc 0 s₁.toNNReal with hAdef
    have hAeq : (fun s => η ω s - (x : ℂ)) '' Icc 0 s₂.toNNReal = A := by
      refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc le_rfl hs12))
      rintro _ ⟨r, hr, rfl⟩
      rcases le_total r s₁.toNNReal with hle | hle
      · exact ⟨r, ⟨hr.1, hle⟩, rfl⟩
      have hr1 : s₁ ≤ (r : ℝ) := by
        have := NNReal.coe_le_coe.2 hle
        rwa [Real.coe_toNNReal _ h1'.1.le] at this
      have hr2 : (r : ℝ) ≤ s₂ := by
        have := NNReal.coe_le_coe.2 hr.2
        rwa [Real.coe_toNNReal _ h2'.1.le] at this
      obtain ⟨q, ⟨hqI, hq⟩, hqr⟩ := hcon ⟨r, ⟨hr1, hr2⟩, rfl⟩
      have hq0 := (hBI ▸ hqI : q ∈ {q | 0 < q ∧ ENNReal.ofReal q < ζ ω}).1
      rw [hBpos q hqI, hBpos _ (hsub ⟨hr1, hr2⟩), Real.toNNReal_coe] at hqr
      have hqr' : η ω q.toNNReal = η ω r := sub_left_inj.1 hqr
      refine ⟨q.toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal (le_of_lt hq)⟩, ?_⟩
      simp only [hqr']
    have hAb : Bornology.IsBounded A := by
      refine (isCompact_Icc.image_of_continuousOn ?_).isBounded
      refine (hηc.mono fun t ht => ?_).sub continuousOn_const
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (ht.2.trans (hs12.trans hs2T.le)))
        (hTc ▸ hT2)
    have hlt1 : (s₁.toNNReal : ℝ≥0∞) < ζ ω := h1'.2
    have hlt2 : (s₂.toNNReal : ℝ≥0∞) < ζ ω := h2'.2
    have f1 := hη'.2.2.2 s₁.toNNReal hlt1
    have f2 := hη'.2.2.2 s₂.toNNReal hlt2
    rw [hhull _ (lt_of_le_of_lt hs12 hs2T), ← hAdef] at f1
    rw [hhull _ hs2T, hAeq] at f2
    have := time_eq_of_filling hwc (NNReal.coe_nonneg s₁.toNNReal) (NNReal.coe_nonneg s₂.toNNReal)
      hAb f1 f2
    rw [Real.coe_toNNReal _ h1'.1.le, Real.coe_toNNReal _ h2'.1.le] at this
    exact h12.ne this
  have hcovers : Covers C B {w | 0 < (w + z).im} := by
    intro s t hst hsub hG
    have hsI := (hBI ▸ hsub ⟨le_rfl, hst.le⟩ : s ∈ {q | 0 < q ∧ ENNReal.ofReal q < ζ ω})
    have htI := (hBI ▸ hsub ⟨hst.le, le_rfl⟩ : t ∈ {q | 0 < q ∧ ENNReal.ofReal q < ζ ω})
    obtain ⟨i, ψ, ψm, ψc, ψ0, hψ⟩ := hLcov s t hsI.1 hst htI.2 fun q hq => by
      have h1 := hG q hq
      change 0 < (B.pos q + z).im at h1
      rwa [hBpos q (hsub hq), sub_add_cancel] at h1
    refine ⟨i, ψ s, ψ t, fun v hv => ?_, hst, ψ, ψm, ψc, rfl, rfl, fun q hq => ?_⟩
    · exact lt_of_lt_of_le ψ0 hv.1
    · have hqI := (hBI ▸ hsub hq : q ∈ {q | 0 < q ∧ ENNReal.ofReal q < ζ ω})
      show Complex.exp _ = B.pos q
      rw [hBpos q (hsub hq), ← hLexp q hqI.1.le hqI.2]
      exact congrArg Complex.exp (hψ q hq)
  have hG : IsOpen {w : ℂ | 0 < (w + z).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.add continuous_const))
  have h1 := noLeaving_of_covers (a := a) (b := B) (C := C) hG haArcs haI haG hbI hbc
    (fun i => (hCω i).1) hCI (fun i => ⟨(hCω i).2.1, (hCω i).2.2⟩) hcovers
  exact ⟨h1.1, h1.2, haR, hret⟩

/-- **Theorem 1.9, the line from a cone point inside and a line from the real line**, on a stretch of
the continued line off the real line, from the statement that the covering lines retrace nothing. -/
theorem theorem_1_9_cone_boundary_continued_of_noRetrace (hoff : OffGraphNoRetrace)
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k α β x θ θ' : ℝ) (z : ℂ) (hk : flowing k)
    (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ' h γ)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (_hη : SingularLine k α β b x θ z P h η ζ)
    (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞) (hξ : GoesOn k α β b θ z P h η ζ ξ T) :
    ∀ᵐ ω ∂P,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ'
      ∀ B : Passage, B.I.OrdConnected →
        B.I ⊆ {q | 0 < q ∧ ENNReal.ofReal q < T ω ∧ 0 < (ξ ω q.toNNReal).im} →
        (∀ q ∈ B.I, B.pos q = ξ ω q.toNNReal - z) →
        CleanPair a B := by
  obtain ⟨hgood, hfit, h0, hlaw', hsample⟩ := moved_data P k α β θ' z hk hα _
    (harmonic_mirrorMean hb α β hz) h hlaw γ hγ
  obtain ⟨hξae, u, hu, hcov⟩ := hξ
  have hC : ∀ᵐ ω ∂P, ∀ i,
      let a := Passage.fromRay (around hWin z) 0 (γ ω) (Seed.flow k α β) θ'
      let C := (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
        (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).passage
      Arcs C ∧ NoLeaving univ a C ∧ NoLeaving univ C a ∧ NoRetrace C := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ae_offGraph_line _ (Seed.flow k α β) (u i) (θ * chi k) hgood hk.2 hfit (hu i)
        (fun ω => moveField (around hWin z) z 0 (h ω)) hlaw',
      cone_off_noLeaving _ (Seed.flow k α β) (u i) (θ * chi k) hgood hk.2 hfit h0 (hu i)
        (fun ω => moveField (around hWin z) z 0 (h ω)) θ' γ hlaw' hsample,
      hoff _ (Seed.flow k α β) (u i) (θ * chi k) hgood hk.2 hfit h0 (hu i) Ω P
        (fun ω => moveField (around hWin z) z 0 (h ω)) hlaw'] with ω h1 h2 h3
    exact ⟨h1.2, h2.1, h2.2, h3⟩
  filter_upwards [hC, hcov, hξae,
    cone_line P k α β θ' z hk _ hgood hfit _ γ hsample] with ω hCω hcovω hξω hA
  intro a B hbI hsubI hBpos
  obtain ⟨haArcs, haI, haR, haG⟩ := hA
  set C : ℕ → Passage := fun i =>
    (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
      (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).passage with hCdef
  have hCI : ∀ i, (C i).I.OrdConnected := fun i => ordConnected_Ioi
  have hbc : ContinuousOn B.pos B.I := by
    refine ContinuousOn.congr (f := fun q => ξ ω q.toNNReal - z) ?_ fun q hq => hBpos q hq
    refine (hξω.2.2.1.comp continuous_real_toNNReal.continuousOn fun q hq => ?_).sub
      continuousOn_const
    exact (hsubI hq).2.1
  have hbG : ∀ q ∈ B.I, B.pos q ∈ {w : ℂ | 0 < (w + z).im} := fun q hq => by
    show 0 < (B.pos q + z).im
    rw [hBpos q hq, sub_add_cancel]
    exact (hsubI hq).2.2
  have hpieces : ∀ s t, s < t → Icc s t ⊆ B.I →
      ∃ i e f, e < f ∧ Icc e f ⊆ (C i).I ∧ B.piece s t = (C i).piece e f := by
    intro s t hst hsub
    exact hcovω B s t (hsubI (hsub ⟨le_rfl, hst.le⟩)).1 hst (hsubI (hsub ⟨hst.le, le_rfl⟩)).2.1
      (fun q hq => (hsubI (hsub hq)).2.2) hsub (fun q hq => hBpos q (hsub hq))
  have hnb : NC B B.I := nc_of_pieces hbc (fun i => (hCω i).1) hCI hpieces
  have hmatch : ∀ s t, s < t → Icc s t ⊆ B.I →
      ∃ i e f, Icc e f ⊆ (C i).I ∧ Match B (C i) s e t f := by
    intro s t hst hsub
    obtain ⟨i, e, f, hef, hsubC, hp⟩ := hpieces s t hst hsub
    exact ⟨i, e, f, hsubC, match_of_piece hst hef (hbc.mono hsub)
      ((arcs_continuousOn (hCω i).1).mono hsubC) (hnb.mono hsub)
      ((nc_of_arcs (hCω i).1).mono hsubC) hp⟩
  have hG : IsOpen {w : ℂ | 0 < (w + z).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.add continuous_const))
  have h1 := noLeaving_of_covers (a := a) (b := B) (C := C) hG haArcs haI haG hbI hbc
    (fun i => (hCω i).1) hCI (fun i => ⟨(hCω i).2.1, (hCω i).2.2.1⟩)
    (fun s t hst hsub _ => hmatch s t hst hsub)
  have h2 := noRetrace_of_covers hbI hbc hnb (fun i => (hCω i).1) hCI (fun i => (hCω i).2.2.2)
    hmatch
  exact ⟨h1.1, h1.2, haR, h2⟩

end IGBlueprint.PrintedIV
