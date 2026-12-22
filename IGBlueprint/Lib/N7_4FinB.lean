import IGBlueprint.Lib.N7_4FinA
import IGBlueprint.Lib.ExtWangWuLevelReach

/-!
# Node 7.4: the lines of a field and of its reading in a region

`Step K F r c d`: while the curve `c` is in the disc of radius `r` of the coordinate `K`, the curve `d`
runs through the same points in the coordinate `F`. `track`: the line of the field `h` and the line of
the reading of `h` in a region step along each other in every compact part of the common window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb)

local notation "I" => unitInterval

/-- The two points correspond in the coordinates `K` and `F`. -/
def Cor (K F : ℂ → ℂ) (p q : Sph) : Prop :=
  ∃ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im ∧ p = pt (K z) ∧ q = pt (F z)

theorem Cor.swap {K F : ℂ → ℂ} {p q : Sph} (h : Cor K F p q) : Cor F K q p := by
  obtain ⟨z, h1, h2, h3, h4⟩ := h
  exact ⟨z, h1, h2, h4, h3⟩

/-- While `c` is in the closed disc of radius `r`, the curve `d` runs through the same points. -/
def Step (K F : ℂ → ℂ) (r : ℝ) (c d : Curve) : Prop :=
  ∀ S ∈ I, (∀ t ∈ Icc 0 S, ∃ z ∈ closedBall (0 : ℂ) r, c.run t = pt (K z)) →
    ∃ s ∈ I, Cor K F (c.run S) (d.run s) ∧
      ∀ q ∈ Icc 0 s, ∃ q' ∈ Icc 0 S, Cor K F (c.run q') (d.run q)

theorem step_of_segments {K F Q T : ℂ → ℂ} (hK : Sym 1 K) {R r r₁ r₂ r₃ : ℝ} (hQ : Sym R Q)
    (hT : Sym R T) (h₁ : 0 < r₁) (h₂ : r₁ < r₂) (h₃ : r₂ < r₃) (hR : r₃ < R)
    (hTF : ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Q z)
    (hon : ∀ w ∈ closedBall (0 : ℂ) r, ∃ z ∈ ball (0 : ℂ) r₁, T z = w)
    {w v : Word} (hw : w.ready) (hv : v.ready) {a b : ℂ → ℝ} (ha : Lift (ball 0 R) Q a)
    (hb : Lift (ball 0 R) (fun z => K (T z)) b) {c d : Curve}
    (hc0 : c.run 0 = pt 0) (hc : c.trace ⊆ closure half) (hd0 : d.run 0 = pt 0)
    (hd : d.trace ⊆ closure half)
    (h : (lau w Q a).segment (nst r₁ r₂ r₃) d =
      (lau v (fun z => K (T z)) b).segment (nst r₁ r₂ r₃) c) :
    Step K F r c d ∧ Step F K r d c := by
  have hE : Sym R (fun z => K (T z)) := hK.comp hT fun z hz => (hTF z hz).1
  have hr1R : r₁ < R := (h₂.trans h₃).trans hR
  have key : ∀ {p q : Sph}, (∃ z ∈ cdisk r₁, q = pt (Q z) ∧ p = pt (K (T z))) → Cor K F p q := by
    rintro p q ⟨z, hz, h1, h2⟩
    have hzR : z ∈ ball (0 : ℂ) R := cdisk_sub_ball hr1R hz
    exact ⟨T z, (hTF z hzR).1, hT.nonneg hzR hz.1, h2, by rw [(hTF z hzR).2, h1]⟩
  constructor
  · intro S hS hin
    obtain ⟨s, hs, h1, h2⟩ := segment_step hQ hE h₁ h₂ h₃ hR hw hv ha hb hc0 hc hd0
      hd h hS fun t ht => by
        obtain ⟨y, hy, hyt⟩ := hin t ht
        obtain ⟨x, hx, rfl⟩ := hon y hy
        exact ⟨x, hx, hyt⟩
    refine ⟨s, hs, key h1, fun q hq => ?_⟩
    obtain ⟨q', hq', h3⟩ := h2 q hq
    exact ⟨q', hq', key h3⟩
  · intro S hS hin
    obtain ⟨s, hs, ⟨z, hz, h1⟩, h2⟩ := segment_step hE hQ h₁ h₂ h₃ hR hv hw hb ha hd0 hd hc0
      hc h.symm hS fun t ht => by
        obtain ⟨y, hy, hyt⟩ := hin t ht
        obtain ⟨x, hx, rfl⟩ := hon y hy
        refine ⟨x, hx, ?_⟩
        rw [hyt, (hTF x (ball_subset_ball hr1R.le hx)).2]
    refine ⟨s, hs, (key ⟨z, hz, h1.symm⟩).swap, fun q hq => ?_⟩
    obtain ⟨q', hq', z', hz', h3⟩ := h2 q hq
    exact ⟨q', hq', (key ⟨z', hz', h3.symm⟩).swap⟩

/-- Marks and heights of the words correspond in the coordinates. -/
def Fits (k : ℝ) (K F : ℂ → ℂ) (v w : Word) : Prop :=
  ∀ x : ℝ, |x| < 1 → ((F x).re ∈ w.marks ↔ (K x).re ∈ v.marks) ∧
    ((F x).re ∉ w.marks → w.heights k (F x).re = v.heights k (K x).re)

/-- **The line of a field and the line of its reading in a region step along each other.** -/
theorem track {k : ℝ} (hk : 0 < k) (h41 : Local41 k) {w v : Word} (hw : w.ready) (hv : v.ready)
    {ψ : SphereMap} (hψ : Emb ψ) {a : ℂ → ℝ} (hl : Lift IGBlueprint.H (localCoord ψ) a)
    {x₀ y₀ : ℝ} (ha0 : Tendsto a (𝓝[IGBlueprint.H] (x₀ : ℂ)) (𝓝 0)) {K F : ℂ → ℂ}
    (hV : View ψ x₀ y₀ K F) (hmat : Fits k K F v w) (Φ : Fam k w)
    {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'} {h : Ω' → HField}
    (hg : AEMeasurable (fun ω => shiftField x₀ (readField k (localCoord ψ) a (h ω))) μ)
    (hlaw : μ.map (fun ω => shiftField x₀ (readField k (localCoord ψ) a (h ω))) = v.field k)
    (hgood : ∀ᵐ ω ∂μ, Φ.good (shiftField y₀ (h ω))) :
    ∀ᵐ ω ∂μ, ∀ l,
      Step K F (rad 1 l)
        (graphPath k v (shiftField x₀ (readField k (localCoord ψ) a (h ω))))
        (graphPath k w (shiftField y₀ (h ω))) ∧
      Step F K (rad 1 l) (graphPath k w (shiftField y₀ (h ω)))
        (graphPath k v (shiftField x₀ (readField k (localCoord ψ) a (h ω)))) := by
  have hK := hV.src
  have hF := hV.tgt
  have hex : ∀ l, ∃ (n : ℕ) (T : ℂ → ℂ) (R : ℝ) (β : ℂ → ℝ), rad (1 / 4) l < R ∧ R ≤ 1 ∧ Sym R T ∧
      (∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Φ.q l n z) ∧
      (∀ w ∈ closedBall (0 : ℂ) (rad 1 l), ∃ z ∈ ball (0 : ℂ) (rad (3 / 4) l), T z = w) ∧
      Lift (ball 0 R) (fun z => K (T z)) β ∧ (∀ x : ℝ, |x| < R → β x = 0) ∧
      ∀ᵐ f ∂v.field k,
        Φ.G l n ((lau v (fun z => K (T z)) β).localField (nestOf l) k f) =
          (lau v (fun z => K (T z)) β).segment (nestOf l) (graphPath k v f) := by
    intro l
    obtain ⟨n, T, R, hR, hR1, hT, hTF, hon⟩ := exists_pair (q := Φ.q l) (Φ.sym l)
      (Φ.dense l) hF (rad_pos le_rfl l) (rad_lt (θ := 3 / 4) (θ' := 1) (by norm_num) l)
      (rad_lt (θ := 1 / 4) (θ' := 3 / 4) (by norm_num) l) (rad_lt_one (by norm_num) l)
    have hE : Sym R (fun z => K (T z)) := hK.comp hT fun z hz => (hTF z hz).1
    obtain ⟨β, hβ, hβ0⟩ := hE.exists_lift
    refine ⟨n, T, R, β, hR, hR1, hT, hTF, hon, hβ, hβ0, ?_⟩
    have hQR : Sym R (Φ.q l n) := (Φ.sym l n).mono hT.pos hR1
    have haR : Lift (ball 0 R) (Φ.q l n) (Φ.a l n) :=
      lift_mono (Φ.lift l n) (ball_subset_ball hR1)
    have ha0 : ∀ x : ℝ, |x| < R → Φ.a l n x = 0 := fun x hx => Φ.lift0 l n x (hx.trans_le hR1)
    have hr3 := rad_pos (θ := 1 / 4) (by norm_num) l
    have hvA : (lau w (Φ.q l n) (Φ.a l n)).valid (nestOf l) := lau_valid hQR hr3 hR hw haR
    have hvB : (lau v (fun z => K (T z)) β).valid (nestOf l) := lau_valid hE hr3 hR hv hβ
    have hmat' : (lau w (Φ.q l n) (Φ.a l n)).matchesOn (nestOf l) k
        (lau v (fun z => K (T z)) β) := by
      refine lau_matches hR haR ha0 hβ hβ0 k fun x hx => ?_
      have hxR : |x| < R := hx.trans hR
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) R := Sym.mem_ball_real.2 hxR
      obtain ⟨h1, h2⟩ := hTF x hxb
      have h3 := hT.real_eq hxR
      rw [h3] at h1 h2
      have h5 := hmat (T x).re (Sym.mem_ball_real.1 h1)
      rw [h2, ← h3] at h5
      exact h5
    exact ae_graph hk hv.1
      (agree_other hk h41 hvA hvB hmat' (Φ.meas l n) (Φ.agree l n)).1
  choose n T R β hR hR1 hT hTF hon hβ hβ0 hag using hex
  have hgeo := ae_graph hk hv.1 (N4_1.ae_paired_geom hk hv.1)
  have hall := hgeo.and (ae_all_iff.2 hag)
  rw [← hlaw] at hall
  filter_upwards [ae_of_ae_map hg hall, hgood] with ω h1 h2 l
  obtain ⟨⟨he0, he⟩, hseg⟩ := h1
  obtain ⟨hd0, hd, hsegd⟩ := h2
  have hQR : Sym (R l) (Φ.q l (n l)) := (Φ.sym l (n l)).mono (hT l).pos (hR1 l)
  have haR : Lift (ball 0 (R l)) (Φ.q l (n l)) (Φ.a l (n l)) :=
    lift_mono (Φ.lift l (n l)) (ball_subset_ball (hR1 l))
  have hE : Sym (R l) (fun z => K (T l z)) := hK.comp (hT l) fun z hz => (hTF l z hz).1
  refine step_of_segments hK hQR (hT l) (rad_pos (by norm_num) l)
    (rad_lt (θ := 1 / 2) (by norm_num) l) (rad_lt (by norm_num) l) (hR l) (hTF l) (hon l) hw hv haR
    (hβ l) he0 he hd0 hd ?_
  have hread := read_view hψ hl ha0 hQR hE haR (hβ l)
    (by simpa using Φ.lift0 l (n l) 0 (by simp))
    (by simpa using hβ0 l 0 (by simpa using (hT l).pos)) (y₀ := y₀)
    (fun z hz => by
      have h1 := (hTF l z hz.2).1
      have hz0 : (0 : ℝ) < z.im := hz.1
      show value (ψ (pt (K (T l z) + (x₀ : ℂ)))) = _
      rw [hV.rel _ h1 ((hT l).nonneg hz.2 hz0.le), (hTF l z hz.2).2]
      rfl)
    (V := hCap (rad (1 / 2) l)) (by
      rw [points_hCap]
      exact halfDisk_sub _ ((rad_lt (by norm_num) l).trans (hR l)).le) k (h ω)
  exact (hsegd l (n l)).symm.trans ((congrArg (Φ.G l (n l)) hread).trans (hseg l))

end IGBlueprint.Lib.N7_4Fin
