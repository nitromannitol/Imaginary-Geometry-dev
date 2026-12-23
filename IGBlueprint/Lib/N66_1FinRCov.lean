import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N62_8FinPrHlp

/-!
# Node 66.1, `ReadStep`: the heights of a bank seen in the cover

`Cbk k u h p t`: the outward field `h`, read through the cover, has the flow line heights of the passage `p` of the cover near the time `t`.
`cbk_of`: such heights come from heights of an image of the passage. `Cbk.off_eq`: they determine the offset of `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

variable {k : ℝ} {u : ℂ} {h : HField} {p : Passage} {t : ℝ}

/-- The cover in the coordinates of the outward half-plane. -/
def cov (u : ℂ) : ℂ → ℂ := localCoord (coverOut u)

/-- **The heights of a bank in the cover.** -/
def Cbk (k : ℝ) (u : ℂ) (h : HField) (p : Passage) (t : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart p σ t r Φ L α ρ → MapsTo Φ (halfDisk r) H →
    ∃ r' ∈ Ioc 0 r, ∀ q ∈ Ioc 0 r', ∀ x ∈ Ioo (-q) q, ∀ y ∈ Ioo (-q) q, x < y →
      boundaryValue (coordField (hCap q) (cov u ∘ Φ) (fun z => α z + coverArgument (Φ z)) (chi k) h) (Ioo (-q) q) (bankHeight k p σ L ρ x y)

/-- A boundary value in a smaller half disc. -/
theorem value_small {r q : ℝ} (hq : q ≤ r) {f : ℂ → ℂ} {α : ℂ → ℝ} (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hm : MapsTo f (halfDisk r) H) (hα : ContinuousOn α (halfDisk r)) {v : ℝ}
    (hv : boundaryValue (coordField (hCap r) f α (chi k) h) (Ioo (-r) r) v) :
    boundaryValue (coordField (hCap q) f α (chi k) h) (Ioo (-q) q) v := by
  have hH : halfDisk q ⊆ halfDisk r := half_mono hq
  have hle : hCap q ≤ hCap r := fun z hz => by
    have hz' : z ∈ points (hCap q) := hz
    rw [cap_pts] at hz'
    show z ∈ points (hCap r)
    rw [cap_pts]; exact hH hz'
  have e : coordField (hCap q) f α (chi k) h = restrictField (hCap q) (coordField (hCap r) f α (chi k) h) := by
    rw [← coord_id (k := k) hle]
    exact (N14_1.coordField_comp_on (g := id) (b := fun _ => 0) (chi k) (by rw [cap_pts]; exact hd) (by rw [cap_pts]; exact hi) (by rw [cap_pts]; exact hm)
      (by rw [cap_pts]; exact hα) differentiableOn_id (injOn_id _) (fun z hz => hle hz) continuousOn_const (fun z _ => rfl) (fun z _ => add_zero _) h).symm
  rw [e]
  refine bv_restrict hle (q := 0) (ε := q) (by rw [cap_pts, Complex.ofReal_zero]; exact inter_comm _ _) hv (Ioo_subset_Ioo (by linarith) hq) fun x hx => ?_
  rwa [zero_sub, zero_add]

/-- **The heights in the cover from the heights of an image.** The field `h'` is `h` in the chart `F`, and `ψ` is the cover read in this chart. -/
theorem cbk_of {F ψ : ℂ → ℂ} {ϑ β : ℂ → ℝ} {T : ℂ → ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (dF : DifferentiableOn ℂ F H) (iF : InjOn F H) (mF : MapsTo F H H) (cϑ : ContinuousOn ϑ H)
    (hd : DifferentiableOn ℂ ψ V) (hi : InjOn ψ V) (hm : MapsTo ψ V H) (hT : PairLift V ψ T) (hdiag : ∀ z ∈ V, Tendsto (T z) (𝓝[≠] z) (𝓝 (β z)))
    (hβ : ContinuousOn β V) (e : ∀ z ∈ V, F (ψ z) = cov u z) (eA : ∀ z ∈ V, β z + ϑ (ψ z) = coverArgument z)
    {a : Passage} {s : ℝ} {I : Set ℝ} {κ : ℝ → ℝ} (C : Carries k 0 V ψ T a p I κ) (hI : I ∈ 𝓝 s) (hts : κ s = t)
    (hb : Banked k (coordField hWin F ϑ (chi k) h) a s) : Cbk k u h p t := by
  intro σ r Φ L α ρ S hΦ
  obtain ⟨r₀, hr₀, g, S', hin, hg⟩ := side_carry hV hd hi hT hdiag C hI hts S
  obtain ⟨r', hr', hv⟩ := hb σ r₀ _ _ _ _ S' fun z hz => hm (hin (half_base hz))
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr₀.2⟩, fun q hq x hx y hy hxy => ?_⟩
  have hqJ : Ioo (-q) q ⊆ Ioo (-r') r' := Ioo_subset_Ioo (by linarith [hq.2]) hq.2
  replace hx := hqJ hx
  replace hy := hqJ hy
  have hJ : Ioo (-r') r' ⊆ Ioo (-r₀) r₀ := Ioo_subset_Ioo (by linarith [hr'.2]) hr'.2
  have hH' : halfDisk r' ⊆ halfDisk r₀ := half_mono hr'.2
  have hJr : Ioo (-r₀) r₀ ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith [hr₀.2]) hr₀.2
  have hB : base r₀ ⊆ base r := base_mono' hr₀.2
  have h3 := hv x hx y hy hxy
  have hα : ContinuousOn α (halfDisk r) := diag_cont (half_convex r) (half_open r) (half_nonempty S.pos) S.diff (S.inj.mono half_base)
    (pairLift_mono S.pair half_base) S.diag
  have hHr : halfDisk r' ⊆ halfDisk r := hH'.trans (half_mono hr₀.2)
  have hsV : MapsTo Φ (halfDisk r') V := fun z hz => hin (half_base (hH' hz))
  have hΦc : ContinuousOn Φ (halfDisk r') := (S.diff.mono hHr).continuousOn
  have e1 : coordField (hCap r') (ψ ∘ Φ) (fun z => α z + β (Φ z)) (chi k) (coordField hWin F ϑ (chi k) h) =
      coordField (hCap r') (cov u ∘ Φ) (fun z => α z + coverArgument (Φ z)) (chi k) h :=
    N14_1.coordField_comp_on (chi k) dF iF mF cϑ (by rw [cap_pts]; exact hd.comp (S.diff.mono hHr) hsV)
      (by rw [cap_pts]; exact hi.comp (S.inj.mono (hHr.trans half_base)) hsV) (by rw [cap_pts]; exact hm.comp hsV)
      (by rw [cap_pts]; exact (hα.mono hHr).add (hβ.comp hΦc hsV)) (fun z hz => e _ (hsV (by rwa [cap_pts] at hz)))
      (fun z hz => by have := eA _ (hsV (by rwa [cap_pts] at hz)); dsimp only; linarith) h
  rw [e1] at h3
  have e2 : bankHeight k a σ (fun z w => L z w + T (Φ z) (Φ w)) (fun x => g (ρ x)) x y = bankHeight k p σ L ρ x y := by
    obtain ⟨x1, x2⟩ := hg x (hJ hx)
    obtain ⟨y1, y2⟩ := hg y (hJ hy)
    have hne : (x : ℂ) ≠ y := fun h => hxy.ne (Complex.ofReal_injective h)
    have px : Φ x = p.pos (ρ x) := (S.mem x (hJr (hJ hx))).2
    have py : Φ y = p.pos (ρ y) := (S.mem y (hJr (hJ hy))).2
    have bx := N62_8Fin.mem_base (hJ hx)
    have hby := N62_8Fin.mem_base (hJ hy)
    have hpne : Φ x ≠ Φ y := fun h => hne (S.inj (hB bx) (hB hby) h)
    have hgne : g (ρ x) ≠ g (ρ y) := fun h => hpne (by rw [px, py, ← x2, ← y2, h])
    unfold bankHeight
    dsimp only
    rcases lt_or_gt_of_ne hgne with h | h
    · have h1 := C.mono x1 y1 h
      have h2 := C.arg _ x1 _ y1 h
      rw [x2, y2] at h1 h2
      rw [min_eq_left h.le, max_eq_right h.le, min_eq_left h1.le, max_eq_right h1.le, px, py]
      linarith
    · have h1 := C.mono y1 x1 h
      have h2 := C.arg _ y1 _ x1 h
      rw [x2, y2] at h1 h2
      rw [min_eq_right h.le, max_eq_left h.le, min_eq_right h1.le, max_eq_left h1.le, (hT.2 _ (hin bx) _ (hin hby) hpne).2, px, py]
      linarith
  rw [e2] at h3
  have hcF : EqOn (F ∘ ψ ∘ Φ) (cov u ∘ Φ) (halfDisk r') := fun z hz => e _ (hsV hz)
  have hψ : MapsTo (ψ ∘ Φ) (halfDisk r') H := hm.comp hsV
  refine value_small hq.2 ((dF.comp (hd.comp (S.diff.mono hHr) hsV) hψ).congr fun z hz => (hcF hz).symm)
    ((iF.comp (hi.comp (S.inj.mono (hHr.trans half_base)) hsV) hψ).congr hcF) ((mF.comp hψ).congr hcF) ?_ h3
  refine ((hα.mono hHr).add ((hβ.comp hΦc hsV).add (cϑ.comp (hd.continuousOn.comp hΦc hsV) hψ))).congr fun z hz => ?_
  have := eA _ (hsV hz)
  show α z + coverArgument (Φ z) = α z + (β (Φ z) + ϑ (ψ (Φ z)))
  rw [this]

/-- The passage with another offset. -/
def reoff (p : Passage) (o : ℝ) : Passage := ⟨p.I, p.pos, p.arg, o⟩

theorem reoff_chart {σ : Side} {r : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ} {ρ : ℝ → ℝ} (S : SideChart p σ t r Φ L α ρ) (o : ℝ) :
    SideChart (reoff p o) σ t r Φ L α ρ := ⟨S.pos, S.cont, S.inj, S.diff, S.pair, S.diag, S.at_, S.time, S.mono, S.mem⟩

/-- **The heights determine the offset.** -/
theorem Cbk.off_eq {o o' : ℝ} (h1 : Cbk k u h (reoff p o) t) (h2 : Cbk k u h (reoff p o') t) (hs : Sided H p t) : o = o' := by
  obtain ⟨σ, r, Φ, L, α, ρ, S, hΦ⟩ := hs
  obtain ⟨r₁, hr₁, a1⟩ := h1 σ r Φ L α ρ (reoff_chart S o) hΦ
  obtain ⟨r₂, hr₂, a2⟩ := h2 σ r Φ L α ρ (reoff_chart S o') hΦ
  have hq : 0 < min r₁ r₂ := lt_min hr₁.1 hr₂.1
  have hx : (0 : ℝ) ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, hq⟩
  have hy : min r₁ r₂ / 2 ∈ Ioo (-min r₁ r₂) (min r₁ r₂) := ⟨by linarith, by linarith⟩
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, hx⟩ (a1 _ ⟨hq, min_le_left _ _⟩ 0 hx _ hy (by linarith))
    (a2 _ ⟨hq, min_le_right _ _⟩ 0 hx _ hy (by linarith))
  unfold bankHeight reoff at this
  dsimp only at this
  linarith

end IGBlueprint.Lib.N66_1Fin
