import MoT.S15B51G

/-!
# Piece 15.B4, I: the pieces on one side of a ray, with a neighbouring ray in them

* `inner_good`: for a suitable list `e` of the pieces on the side `s` of the ray `j`, the chain of these pieces with the parts of the ray `j'` is a chain cut
  by independent chords. So 15.B1 holds in it (`Fine`).
* `nest_sub`: then lengths along the ray `j`, read in the sector next to it, are the lengths read in the whole side (13.S1, and `sub_at` of 13.M).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15B51

open MoT.Anc MoT.Sk13 MoT.S13M
open MoT.S13F (pos pos_mem Beyond width subPos)
open IGBlueprint.Lib.N5_3Fin (Good)

variable {γ : ℝ}

/-- The chords are simple, and every cut of the chain matches. -/
def Fine (γ : ℝ) (q : RawChain (Dec hWin 1)) : Prop := Chords q ∧ ∀ f, IsCut γ q f → Matches γ q f

/-- 15.B1 for every representation (13.R2). -/
theorem fine_law (hγ : γ ∈ Ioo 0 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {ρ : Measure (RawChain HField)} (h : Rep γ (x + y) ρ) :
    ∀ᵐ q ∂cutAux γ x y ρ, Fine γ q := by
  have pρ := h.prob
  have h1 : CutMatches γ (cutAux γ x y ρ) :=
    S13R1.same_matching hγ hx hy (ρ' := rawWedge γ (x + y)) h.law (rep_wedge hγ (add_pos hx hy)).reg (MoT.Sk15.join_15_4 γ x y hγ hx hy).2.1
  have pw := prob_fanLaw hγ (pos2 hx hy)
  have h2 : ∀ᵐ q ∂cutAux γ x y ρ, ∀ i l h c, q i = some (l, h, c) → Good (c 0) := by
    rw [cutAux_fan hγ hx hy]
    exact S13S2.ae_decorate ((S13C1.fan_good hγ _ (pos2 hx hy)).mono fun c h => h.1 0)
  filter_upwards [h1, h2] with q h3 h4
  exact ⟨h4, h3.2⟩

/-- **The pieces on one side of the ray `j` with the ray `j'`.** -/
theorem inner_good (hγ : γ ∈ Ioo 0 2) {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {s : Side} {j j' : Fin n} (hs : Beyond s (pos w j) (pos w j'))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : subPos s (pos w j) (pos w j') = a) (h2 : width s (∑ i, w i) (pos w j) = a + b)
    {ρ : Measure (RawChain HField)} (h : Rep γ (∑ i, w i) ρ) :
    ∀ᵐ r ∂decorate ρ (fanLaw γ w), ∃ e : CutData, e.Of γ half (walls (sideOf s)) (keep j r) ∧ S13C0.Labelled e.out ∧ Fine γ (inner e r j') := by
  have pρ := h.prob
  have hpβ := prob_fanLaw hγ hw
  have hpD := prob_decorate ρ (fanLaw γ w)
  have hpl := S13S2.prob_adj hγ (pos_mem hw j)
  have hpν : IsProbabilityMeasure (adjLaw (γ ^ 2) (a - 2) (b - 2)) := by
    have := S13S2.prob_adj hγ (T := a + b) (x := a) ⟨ha, by linarith⟩
    rwa [add_sub_cancel_left] at this
  obtain ⟨q, hq, -, hL⟩ := S13S2.fan_listed hγ hw s j
  obtain ⟨G, hG, hGe, hGl⟩ := S13S2.fan_bead hγ hw hs h1 h2 hq
  obtain ⟨hθm, hθ⟩ := S13S2.theta_law (ρ := ρ) hG hGl
  have hpo := S13S2.prob_oneCurve (adjLaw (γ ^ 2) (a - 2) (b - 2))
  have hpo' := S13S2.prob_oneCurve (adjLaw (γ ^ 2) (pos w j - 2) (∑ i, w i - pos w j - 2))
  set ξ : Measure (ℕ → ℕ → Curve) := Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : ℕ => adjLaw (γ ^ 2) (a - 2) (b - 2) with hξ
  have hkeep := keep_law hγ hw j ρ
  set M := cutAux γ (pos w j) (∑ i, w i - pos w j) ρ with hM
  have hpM : IsProbabilityMeasure M := S13S2.prob_decorate _ _
  have hE := S13S2.measurable_listOut (s := s) hq γ
  have hat : Measurable fun p : (RawChain HField × (ℕ → Fin n → Curve)) × (ℕ → ℕ → Curve) => (attach p.1, p.2) :=
    (S15O1.measurable_attach.comp measurable_fst).prodMk measurable_snd
  have hN : (decorate ρ (fanLaw γ w)).prod ξ =
      ((ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)).prod ξ).map (fun p => (attach p.1, p.2)) := by
    have := Measure.map_prod_map (ρ.prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)) ξ S15O1.measurable_attach measurable_id
    rw [Measure.map_id] at this
    unfold decorate
    rw [asProb_eq, this]; rfl
  have hI := S13S2.measurable_innerList (j := j) (j' := j') (γ := γ) (s := s) hq hG
  have hm2 : Measurable fun p : RawChain (Dec hWin 1) × (ℕ → Fin 1 → Curve) => attach (S13S2.listOut γ s q p.1, p.2) :=
    S15O1.measurable_attach.comp ((hE.comp measurable_fst).prodMk measurable_snd)
  have hinner : ((decorate ρ (fanLaw γ w)).prod ξ).map (S13S2.innerList γ s q G j j') = cutAux γ a b (M.map (S13S2.listOut γ s q)) := by
    rw [← S13S2.cutAux_eq a b hE, hM]
    unfold cutAux
    rw [← hθ, Measure.map_map hm2 hθm, hN, Measure.map_map hI hat]
    congr 1
    funext p
    obtain ⟨⟨h, c⟩, η⟩ := p
    exact S13S2.innerList_attach h c η
  -- what almost every chain has
  have hgood : ∀ᵐ r ∂decorate ρ (fanLaw γ w), S13C0.Labelled (keep j r) ∧ (∀ i l h c, r i = some (l, h, c) → S13S2.Listed s q (c j)) ∧
      (∀ i l h c, r i = some (l, h, c) → S13C0.GoodWalls (walls (sideOf s) (c ∘ fun _ : Fin 1 => j))) ∧
      (∀ i l h c, r i = some (l, h, c) → ∀ p : Pocket, p.ofChord (c j) → p.side = s → p.follows (c j')) := by
    have hx := pos_mem hw j
    have hx' := sub_pos.2 hx.2
    have h7 : ∀ᵐ c ∂fanLaw γ w, S13C0.GoodWalls (walls (sideOf s) (c ∘ fun _ : Fin 1 => j)) := by
      have h8 := fan_project hγ hw (v := ![pos w j, ∑ i, w i - pos w j]) (fun _ => j) (by simp) (fun i => by rw [pos_first (by omega)]; rfl)
      have h9 := (S13C1.walls_geometry hγ _ (pos2 hx.1 hx')).mono fun c h => h.1 (sideOf s)
      rw [← h8] at h9
      exact ae_of_ae_map (measurable_pi_iff.2 fun i => measurable_pi_apply _).aemeasurable h9
    filter_upwards [ae_forget h.reg, S13S2.ae_decorate hL, S13S2.ae_decorate h7, S13S2.ae_decorate (S13S2.fan_follows hγ hw hs)] with r h3 h4 h5 h6
    exact ⟨S13S2.labelled_forget (by rw [S13S2.forget_keep]; exact h3.labels), h4, h5, h6⟩
  have hls : ∀ {r : RawChain (Dec hWin n)}, (∀ i l h c, r i = some (l, h, c) → S13S2.Listed s q (c j)) →
      ∀ i l h c, keep j r i = some (l, h, c) → S13S2.Listed s q (c 0) := fun {r} H i l h c e => by
    obtain ⟨p, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl, rfl⟩ : p.1 = l ∧ p.2.1 = h ∧ (fun _ : Fin 1 => p.2.2 j) = c := by simpa using e2
    exact H i p.1 p.2.1 p.2.2 e1
  -- the pieces are again a wedge
  have hlaw : (M.map (S13S2.listOut γ s q)).map (plainBeads γ) = wedge γ (a + b) := by
    have h3 : (decorate ρ (fanLaw γ w)).map (fun r => sector γ (sideOf s) (keep j r)) = wedge γ (a + b) := by
      have h4 := keep_sides hγ hw j h
      rw [← h2]
      cases s
      · exact (law_fst h4).2
      · exact (law_snd h4).2
    rw [← h3, ← hkeep, Measure.map_map hE (measurable_keep j), Measure.map_map (measurable_plainBeads γ) (hE.comp (measurable_keep j))]
    refine Measure.map_congr (hgood.mono fun r hr => ?_)
    refine (S13S2.sector_list hr.1 (hls hr.2.1) fun i l h c e => ?_).symm
    obtain ⟨p, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl, rfl⟩ : p.1 = l ∧ p.2.1 = h ∧ (fun _ : Fin 1 => p.2.2 j) = c := by simpa using e2
    exact hr.2.2.1 i p.1 p.2.1 p.2.2 e1
  have hpE : IsProbabilityMeasure (M.map (S13S2.listOut γ s q)) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hrep : Rep γ (a + b) (M.map (S13S2.listOut γ s q)) :=
    ⟨hpE, hlaw, (S13R1.same_law hγ (ρ' := rawWedge γ (a + b)) hlaw (rep_wedge hγ (add_pos ha hb)).reg).1.1⟩
  have hfine := fine_law hγ ha hb hrep
  rw [← hinner] at hfine
  have hf := Measure.ae_ae_of_ae_prod (ae_of_ae_map hI.aemeasurable hfine)
  filter_upwards [hgood, hf] with r hr hη
  obtain ⟨η, hη⟩ := hη.exists
  obtain ⟨hlab, e, he, heo, hei, heF⟩ := S13S2.list_of (γ := γ) hr.1 (hls hr.2.1)
  refine ⟨e, he, heo ▸ hlab, ?_⟩
  rwa [S13S2.inner_eq hGe hr.2.2.2 heo hei heF]

/-- **The length read in the next sector is the length read in the whole side.** -/
theorem nest_sub {r : RawChain (Dec hWin 2)} {s : Side} {j j' : Fin 2} (hwj : ∀ c, walls 1 c s.opp = c j)
    (hc : ∀ i l h c, r i = some (l, h, c) → Good (c j)) {e : CutData} (he : e.Of γ half (walls (sideOf s)) (keep j r)) (hl : S13C0.Labelled e.out)
    (hQ : Fine γ (Sk13.inner e r j')) {d f : Side → CutData} (hf : NestedCut γ e (Sk13.inner e r j') d f) {d₁ : CutData}
    (hd₁ : d₁.Of γ half (walls 1) r) (hd : d s.opp = d₁) (i : ℕ) (t : ℝ) (v : ℝ≥0∞) (h : At γ d₁ s.opp i t v) : At γ e s.opp i t v := by
  have hkp : ∀ {i l h c}, r i = some (l, h, c) → keep j r i = some (l, h, fun _ => c j) := fun {i l h c} e => by simp [keep, RawChain.map, e]
  have hG : Chords (keep j r) := fun i l h c e => by
    obtain ⟨p, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl, rfl⟩ : p.1 = l ∧ p.2.1 = h ∧ (fun _ : Fin 1 => p.2.2 j) = c := by simpa using e2
    exact hc i p.1 p.2.1 p.2.2 e1
  have hfg : forget (Sk13.inner e r j') = e.out := by
    funext m
    show ((e.out m).map _).map _ = _
    cases e.out m <;> rfl
  have hM := hQ.2 f hf.cut
  have hA : Along (keep j r) d₁ s.opp := fun m hm => by
    obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, h, c, e1, hp, -⟩ := hd₁.1 m l' g hg
    refine ⟨l, h, _, hkp e1, fun x hx => ?_⟩
    obtain ⟨-, k0, -, k1, -, -, k2, k3⟩ := hp.2 s.opp
    rw [hwj] at k3
    have h4 : (d₁.piece m).u s.opp x ∈ Ioo _ _ := k2 ▸ mem_image_of_mem _ hx
    exact ⟨k3 x hx, k0.trans h4.1.le, h4.2.le.trans k1⟩
  have hNe : Nest e d₁ (f s.opp) := by
    refine ⟨by rw [hf.out, hd], fun m hm => ?_, fun m hm => ?_⟩
    · rw [hf.idx s.opp m (by rwa [hd]), hd]
    · have := hf.chart s.opp m (by rwa [hd])
      rwa [hd] at this
  exact sub_at hG (Lists.along he) hA hNe (hf.cut s.opp) (S13S2.labelled_forget (by rwa [hfg])) hQ.1
    ⟨fun m l' g hg l h c e1 B hB hm => hM.outer s.opp m l' g hg l h c e1 B hB hm, fun i l h c e1 => (hM.contact i l h c e1).2⟩ hfg h

end MoT.S15B51
