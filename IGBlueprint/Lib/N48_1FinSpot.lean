import IGBlueprint.Lib.N48_1FinClean

/-!
# Node 48.1: a limit of contacts gives a clean disk at a point of a countable dense set

`Spot`: a point of the two lines at which contacts accumulate and which is on none of the two next walls.
`clean_of_spot`: then the disk at some point of a given dense set is clean.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_8Geo
open IGBlueprint.Lib.N28_4Fin (Nice)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- A point of the lower line where contacts with the upper line accumulate, off the two next walls. -/
structure Spot (f g : ℝ → ℂ) (s : ℝ) : Prop where
  acc : ∀ ε > 0, ∃ s₁ s₂, s - ε < s₁ ∧ s₁ < s₂ ∧ s₂ < s + ε ∧ f s₁ ∈ range g ∧ f s₂ ∈ range g
  self : f s ∉ range (deck 1 ∘ f)
  low : f s ∉ range (deck (-1) ∘ g)

variable {A B : PlaneRay} {k : ℝ} {n : ℤ} {z : ℂ}

theorem Spot.contact {f g : ℝ → ℂ} {s : ℝ} (h : Spot f g s) (hf : ProperLine f) (hg : ProperLine g) : ∃ t, g t = f s := by
  have hc : IsClosed (f ⁻¹' range g) := (N29_9Fin.line_embedding hg).isClosed_range.preimage hf.cont
  have h1 : s ∈ closure (f ⁻¹' range g) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨s₁, s₂, a, b, c, d, -⟩ := h.acc ε hε
    exact ⟨s₁, d, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  rw [hc.closure_eq] at h1
  exact h1

theorem clean_of_spot (hA : Nice A) (hB : Nice B) (hfg : Below (lowA A) (upB B n)) (hgf : Below (upB B n) (deck 1 ∘ lowA A))
    (hna : ∀ s₁ s₂, s₁ < s₂ → ∃ r ∈ Ioo s₁ s₂, lowA A r ∉ range (upB B n)) {s : ℝ} (hs : Spot (lowA A) (upB B n) s)
    {c : Contour} (hc : c.onDisks k (A.sequence, (B.addIndex n).sequence) z .left) {S : Set ℂ} (hS : Dense S) :
    ∃ w ∈ S, w ∈ points (c.openSide z .left) ∧
      (diskAt k (A.sequence, (B.addIndex n).sequence) .left (w - z)).cleanLower k z (A.sequence, (B.addIndex n).sequence) := by
  set f := lowA A with hfdef
  set g := upB B n with hgdef
  have hf : ProperLine f := N29_11Fin.properLine hA 0
  have hg : ProperLine g := N29_11Fin.properLine hB (n + 1)
  obtain ⟨t, ht⟩ := hs.contact hf hg
  set O : Set ℂ := ball (f s) 1 ∩ ((range (deck 1 ∘ f))ᶜ ∩ (range (deck (-1) ∘ g))ᶜ) with hO
  have hOo : IsOpen O := isOpen_ball.inter
    ((N29_9Fin.line_embedding (N29_2.properLine_deck hf 1)).isClosed_range.isOpen_compl.inter
      (N29_9Fin.line_embedding (N29_2.properLine_deck hg (-1))).isClosed_range.isOpen_compl)
  obtain ⟨s₀, s₁, t₀, t₁, C, hC⟩ := small_cell hf hg hfg ht hs.acc hna hOo
    ⟨mem_ball_self one_pos, hs.self, hs.low⟩
  set I := pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁) with hI
  have hJ := C.jordan hf hg
  have hIo : IsOpen I := (InteractingSLE.WangWu.isOpen_jordanIn hJ).preimage continuous_pk
  have hIG : I ⊆ Gap f g := fun w hw => pk_image_iff.1 (C.inside_gap hf hg hfg hw)
  have hIne : I.Nonempty := by
    obtain ⟨h, -, h2⟩ := InteractingSLE.WangWu.exists_homeomorph_jordanIn hJ
    have h3 : (jordanIn (loop f g s₀ s₁ t₀ t₁)).Nonempty := by rw [← h2]; exact ⟨_, mem_image_of_mem _ (mem_ball_self one_pos)⟩
    obtain ⟨w, hw⟩ := h3
    obtain ⟨p, -, rfl⟩ := C.inside_gap hf hg hfg hw
    exact ⟨p, hw⟩
  set d : Walls := (A.sequence, (B.addIndex n).sequence) with hd
  have hG : (incidentPair k d .left).1.gapRegion (incidentPair k d .left).2 = Gap f g := by
    have h1 := N34_5Fin.sheet_pos hA (Seed.flow k 0 0) (π/2) 0 0
    have h2 := N34_5Fin.sheet_pos hB (Seed.flow k 0 0) (-π/2) n 1
    rw [N26_1Fin.addIndex_zero, add_zero] at h1
    show upSet (sheets _ _ _ 0).pos ∩ downSet (sheets _ _ _ 1).pos = _
    rw [h1, h2]; rfl
  obtain ⟨hbij, hex, -⟩ := hc
  simp only [hG] at hbij
  have hWo : IsOpen ((fun u => Complex.exp u + z) '' I) := by
    have : (fun u => Complex.exp u + z) '' I = (fun x => x + z) '' (Complex.exp '' I) := by
      rw [image_image]
    rw [this]
    exact (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hIo)
  obtain ⟨w, ⟨p, hp, hpw⟩, hwS⟩ := hS.inter_open_nonempty _ hWo (hIne.image _)
  have hwV : w ∈ points (c.openSide z .left) := hpw ▸ hbij.mapsTo (hIG hp)
  obtain ⟨l, h1, h2, h3⟩ := hex _ ⟨w, hwV, rfl⟩
  have h4 : w - z ∈ l.physical := by
    have h5 : w ∈ points (l.window z) := by rw [h3]; exact mem_connectedComponentIn hwV
    obtain ⟨y, hy, he⟩ := interior_subset h5
    rw [← he]; simpa using hy
  have hspec := Classical.epsilon_spec (p := fun l : Lens => l.atWalls k d .left ∧ l.scaled ∧ w - z ∈ l.physical) ⟨l, h1, h2, h4⟩
  change (diskAt k d .left (w - z)).atWalls k d .left ∧ (diskAt k d .left (w - z)).scaled ∧ _ at hspec
  set m := diskAt k d .left (w - z) with hm
  obtain ⟨m1, m2, q, hq, hqw⟩ := hspec
  replace hq : q ∈ points m.dom := hq
  refine ⟨w, hwS, hwV, ?_⟩
  obtain ⟨y, hy, hU⟩ : IsComp (Gap f g) (points m.dom) := hG ▸ m1.1.2.1
  have hqG : q ∈ Gap f g := by rw [hU] at hq; exact connectedComponentIn_subset _ _ hq
  have hqp : q = p := hbij.injOn hqG (hIG hp) (by
    show Complex.exp q + z = Complex.exp p + z
    rw [hqw, sub_add_cancel]; exact hpw.symm)
  have hdom : points m.dom = I := by
    rw [hU] at hq ⊢
    rw [connectedComponentIn_eq hq, hqp]
    exact C.comp_eq hf hg hfg hp
  refine clean_lens hA hB hfg hgf C hC (fun x hx y hy => ?_) ?_ ?_ m1 m2 hdom
  · have h5 := mem_ball.1 hx.1
    have h6 := mem_ball.1 hy.1
    linarith [dist_triangle_right x y (f s)]
  · exact Set.disjoint_left.2 fun x hx => hx.2.1
  · exact Set.disjoint_left.2 fun x hx => hx.2.2

end IGBlueprint.Lib.N48_1Fin
