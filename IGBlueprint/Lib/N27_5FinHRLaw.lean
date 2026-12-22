import IGBlueprint.Lib.N27_5FinHRVal
import IGBlueprint.Lib.N27_3FinFam

/-!
# Node 27.5, the heights read from the field: the field at the tip of a stopped ray

`TipVal`: the component of a cut disc at the tip of a ray has a tip chart, normalized at one point, in which the
field of the ray has the boundary value of the bare word. `law_tip`: this holds almost surely for a ray and its
field stopped at an exit stop, at every new tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N24_3Fin (hull_trace)
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs phys inest)
open IGBlueprint.Lib.N27_5Fin (TipX tmG chartMap)
open IGBlueprint.Lib.N27_3K7 (rcd)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)

/-- **The field at a tip.** -/
def TipVal {W : Window} (p : Seed) (e : PlaneRay) (h : Fld W) (τ : ℝ) (c : ℂ) (ρ : ℝ) (w : ℂ) : Prop :=
  ∃ (o : Opening) (G k₀ : ℂ → ℂ) (δ : ℝ) (ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ), Tip (e.trace τ) o G k₀ δ ∧ Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃ ∧
    o.a.w = -e.U τ ∧ BijOn (chartMap e τ o G) H (cell c ρ w (e.trace τ)) ∧ chartMap e τ o G Complex.I = w ∧
    (∀ ε > 0, ∃ s > 0, ball (e.η τ) s \ e.trace τ ⊆ chartMap e τ o G '' (H ∩ ball 0 ε)) ∧
    Val (pullAdd hWin (chartMap e τ o G) (tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) h) (val0 p.q)

/-- The disc as a window. -/
def dsk (c : ℂ) (ρ : ℝ) : Window := ⟨ball c ρ, isOpen_ball⟩

theorem points_dsk (c : ℂ) (ρ : ℝ) : points (dsk c ρ) = ball c ρ := rfl

/-- A branch of the logarithm on a disc. -/
theorem exists_sheet {c : ℂ} {ρ : ℝ} (h0 : (0 : ℂ) ∉ ball c ρ) : ∃ l : Sheet, l.z = 0 ∧ l.over (dsk c ρ) := by
  rcases le_or_gt ρ 0 with h | h
  · have he : ball c ρ = ∅ := ball_eq_empty.2 h
    refine ⟨⟨0, fun _ => 0⟩, rfl, differentiableOn_const _, fun w hw => ?_⟩
    rw [points_dsk, he] at hw; exact hw.elim
  obtain ⟨l, hl, hle⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected
    (isOpen_ball (x := c) (ε := ρ)) (InteractingSLE.isSimplyConnected_ball c h) differentiableOn_id
    fun z hz he => h0 (he ▸ hz)
  exact ⟨⟨0, l⟩, rfl, hl, fun w hw => by rw [sub_zero]; exact hle w hw⟩

/-- **The field at the tip of a stopped ray.** -/
theorem law_tip {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window} {m : ℂ → ℝ} (hU : properData U m)
    (hV : exitWindow V U) {T : PlaneRay → ℝ} (hstop : exitStop V (exitJoint p m V U) T) {c : ℂ} {ρ : ℝ} (w : ℂ)
    (hcl : closure (ball c ρ) ⊆ points V) (h0 : (0 : ℂ) ∉ ball c ρ) :
    ∀ᵐ x ∂exitJoint p m V U, (∀ u < T x.1, x.1.η u ≠ x.1.η (T x.1)) →
      x.1.η (T x.1) ∈ ball c ρ →
      (∀ s > 0, ((ball (x.1.η (T x.1)) s \ x.1.trace (T x.1)) ∩ cell c ρ w (x.1.trace (T x.1))).Nonempty) →
        TipVal p x.1 x.2 (T x.1) c ρ w := by
  obtain ⟨hprob, hstd, hadm, hm, K, hK, hKx⟩ := own_stop' hp hU hV hstop
  set J := exitJoint p m V U
  have hVU : V ≤ U := fun z hz => hV.2.2.2 (subset_closure hz)
  have hDV : dsk c ρ ≤ V := fun z hz => hcl (subset_closure hz)
  have hDU : dsk c ρ ≤ U := hDV.trans hVU
  obtain ⟨l, hlz, hl⟩ := exists_sheet h0
  obtain ⟨Φ, G, hΦm, hG, hΦG, hΦ⟩ := exists_chart_one c ρ 0 w
  obtain ⟨a, ha, h𝒳⟩ := exists_read_family hΦm hG (U := dsk c ρ) hΦG (chi p.q)
  obtain ⟨𝒳, h𝒳m, h𝒳e⟩ := h𝒳 hWin subset_rfl
  let E : ExitPair U → HField := fun x => 𝒳 (rcdAt T x.1, l.field (dsk c ρ) p x.2)
  have hF : Measurable fun h : Fld U => l.field (dsk c ρ) p h :=
    (N25_2.measurable_add_fld _).comp (N2_3R.measurable_restrictField hDU)
  have hE : AEMeasurable E J := h𝒳m.comp_aemeasurable (hm.prodMk (hF.comp measurable_snd).aemeasurable)
  have hpr : ∀ᵐ x ∂J, IsProbabilityMeasure (K (rcdAt T x.1)) := hKx.mono fun x h => h.1
  have hrec : ∀ᵐ x ∂J, ∀ᵐ x' ∂K (rcdAt T x.1), rcdAt T x'.1 = rcdAt T x.1 :=
    hKx.mono fun x h => h.2.1.mono fun _ h => h.1
  have j1 := joint_const hstd hm (measurable_lv.comp_aemeasurable hE) hK hpr hrec
  have j2 := joint_ae hstd hm measurableSet_hasV hE hK hpr hrec
  filter_upwards [hadm, hKx, ae_new_all' hp hq hU hV, j1, j2] with x h1 ⟨h2, h3, h4⟩ h5 b1 b2 hfr hmem hnear
  set e := x.1 with he
  set τ := T e with hτd
  have hg : e.geometricTo (e.exitTime V) := h1.1.2.1.1
  have hτ : τ ≤ e.exitTime V := h1.2
  have hN : New e τ := h5 τ hτ hfr
  have hgood : (rcd e τ).2 ∈ IGBlueprint.Lib.N22_1Fin.Good := N22_1Fin.good_absolute h1.1.good τ
  have hgeo : (rcd e τ).2.geometricTo (rcd e τ).1 := N27_3K1.rcd_geo hg hτ
  have hhul : hul 0 (rcd e τ) = e.trace τ := hul_rcd
  have hout : ¬ hul 0 (rcd e τ) ⊆ ball c ρ := fun h => h0 (h (by rw [hhul]; exact (hull_trace hg hτ).zero))
  obtain ⟨s, hs, δ₁, hδ₁, hport⟩ := bank_port hN hg hτ hmem
  obtain ⟨-, hbk⟩ := hport w (hnear s hs)
  obtain ⟨hrG, d1, d2, dI, dA⟩ := hΦ (rcd e τ) hgood hgeo hout δ₁ hδ₁ (by rw [hhul]; exact hbk)
  rw [hhul] at d2
  obtain ⟨o, G₀, k₀, δ, ℓ₁, ℓ₂, ℓ₃, D, X, hX⟩ := tipX_of hN hg hτ hp hcl d1 d2.injOn
    (d2.mapsTo.mono_right (cell_subset _ _ _ _)) dA
  set Ψ := Φ (rcd e τ) with hΨ
  have hΨU : MapsTo Ψ H (points U) := fun u hu => hDU (cell_subset _ _ _ _ (d2.mapsTo hu)).1
  have hΨD : MapsTo Ψ H (points (dsk c ρ)) := fun u hu => (cell_subset _ _ _ _ (d2.mapsTo hu)).1
  have hrcd : rcdAt T e = rcd e τ := rfl
  rw [hrcd] at h2 h3 h4 b1 b2
  -- the branches
  have hA : Lift H Ψ (a (rcd e τ)) := ha _ hrG
  obtain ⟨n₁, n₂, t1, t2⟩ := turns X.C X.L hX hA (Λ := fun u => l.log (Ψ u))
    (hl.1.continuousOn.comp d1.continuousOn hΨD) fun u hu => by rw [hl.2 _ (hΨD hu), hlz, sub_zero]
  set b : ℂ → ℝ := fun u => l.insertion p (Ψ u) + -chi p.q * a (rcd e τ) u with hb
  set κ := chi p.q * (n₁ * fullTurn) + p.A * (n₂ * fullTurn) with hκ
  have hbc : ContinuousOn b H := ((N28_2Fin.continuousOn_insertion hl p).comp d1.continuousOn hΨD).add
    (continuousOn_const.mul hA.1)
  have htm : ∀ u ∈ H, tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃ u = b u + -κ := fun u hu => by
    rw [tmG_eq p (l := l) (Φ := Ψ) (t1 u hu) (t2 u hu)]; ring
  have hEe : ∀ h : Fld U, 𝒳 (rcd e τ, l.field (dsk c ρ) p h) = pullAdd hWin Ψ b h := fun h => by
    rw [h𝒳e _ hrG]
    exact field_pull hDU hl p d1 d2.injOn hΨD (continuousOn_const.mul hA.1) h
  -- the fibre
  have hfib : ∀ᵐ x' ∂K (rcd e τ), Val (E x') (val0 p.q + κ) := by
    have ht := h4 o (inest G₀ k₀ 1 D) (by rw [X.w]; exact (lifted_absolute _ _ _).symm) X.usable X.unf (by
      intro z hz
      show localCoord ((e.absolute τ).inv τ) (o.f z) ∈ _
      rw [inv_absolute, inv_eq hg hτ]
      exact X.maps hz)
    have hrec' : ∀ᵐ x' ∂K (rcd e τ), x'.1.absolute τ = e.absolute τ ∧ Adm p V x'.1 := by
      filter_upwards [h3] with x' hx'
      have a1 : T x'.1 = τ := congrArg Prod.fst hx'.1
      have a2 : x'.1.absolute (T x'.1) = e.absolute τ := congrArg Prod.snd hx'.1
      rw [a1] at a2; exact ⟨a2, hx'.2.1⟩
    have hf := fibre_val X hVU hp hg hτ (fun u hu => by rw [hX hu]; exact hΨU hu) hrec' ht
    filter_upwards [hf, h3] with x' a1 a2
    show Val (𝒳 (rcdAt T x'.1, _)) _
    rw [a2.1, hEe]
    have a3 := val_shift (Φ := chartMap e τ o G₀) (Ψ := Ψ) (b := tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (b' := b) (K := κ)
      X.C.phys_diff X.C.phys_inj (fun u hu => by rw [hX hu]; exact hΨU hu) (tmG_contH X.C X.L p) hX.symm
      (fun u hu => by rw [htm u hu]; ring) a1
    exact a3
  have h6 : lv (E x) = val0 p.q + κ := b1 _ (hfib.mono fun x' h => h.lv_eq)
  have h7 : Val (E x) (val0 p.q + κ) := by
    have h8 : E x ∈ hasV := b2 (hfib.mono fun x' h => by
      show Val _ _
      rw [h.lv_eq]; exact h)
    rw [← h6]; exact h8
  have h9 : Val (pullAdd hWin Ψ b x.2) (val0 p.q + κ) := by rw [← hEe]; exact h7
  refine ⟨o, G₀, k₀, δ, ℓ₁, ℓ₂, ℓ₃, X.C, X.L, by rw [X.w]; rfl, d2.congr hX.symm,
    (hX mem_I).trans dI, fun ε hε => ?_, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := tip_onto hN hg hτ dA hε
    refine ⟨s, hs, hs'.trans (image_congr fun u hu => ?_).symm.subset⟩
    exact hX hu.1
  · have := val_shift (Φ := Ψ) (Ψ := chartMap e τ o G₀) (b := b) (b' := tmG p (e.trace τ) ℓ₁ ℓ₂ ℓ₃) (K := -κ)
      d1 d2.injOn hΨU hbc hX htm h9
    rwa [add_neg_cancel_right] at this

end IGBlueprint.Lib.N27_5FinHR
