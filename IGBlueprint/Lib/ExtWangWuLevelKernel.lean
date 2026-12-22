import IGBlueprint.Lib.ExtWangWuLevelReach
import IGBlueprint.Lib.ExtWangWuLevelField

/-! # The end of a restarted line read by another line

The kernel form of the contact step: two level lines of one field, seen in a common symmetric
coordinate. Only the first clause of node 4.1 at `q = 4` enters, as the hypothesis `Local41 4`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin

theorem chi_four : chi 4 = 0 := InteractingSLE.WangWu.chiC_four

/-- **The local fields of the two launches agree.** -/
theorem read_pull {m Q E : ℂ → ℂ} (hm : DifferentiableOn ℂ m H) (hmi : InjOn m H)
    (hmm : MapsTo m H H) {R : ℝ} (hE : Sym R E) {r₁ r₂ r₃ : ℝ} (hr : r₂ < R)
    (hQE : ∀ z ∈ ball (0 : ℂ) R, 0 < z.im → m (E z) = Q z) (w v : Word) (a b : ℂ → ℝ)
    (h : HField) :
    (lau v E b).localField (nst r₁ r₂ r₃) 4 (pull m h) =
      (lau w Q a).localField (nst r₁ r₂ r₃) 4 h := by
  rw [lau_field, lau_field]
  unfold coordField pull
  rw [chi_four]
  simp only [neg_zero, zero_mul]
  have hsub : points (hCap r₂) ⊆ IGBlueprint.H ∩ ball (0 : ℂ) R := by
    rw [points_hCap]
    exact halfDisk_sub r₂ hr.le
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hCap r₂) hm hmi hmm
    (a := fun _ => 0) continuousOn_const (g := E) (hE.diff.mono (hsub.trans inter_subset_right))
    (hE.inj.mono (hsub.trans inter_subset_right))
    (fun z hz => hE.up z (hsub hz).2 (hsub hz).1) (b := fun _ => 0) continuousOn_const h
  simp only [add_zero] at h1
  rw [h1]
  exact N29_1.pullAdd_eqOn (fun z hz => hQE z (hsub hz).2 (hsub hz).1) (fun _ _ => rfl) h

/-- **The kernel form of the contact step.** -/
theorem pole_kernel (h41 : Local41 4) {w v : Word} (hw : w.ready) (hv : v.ready) {K F m : ℂ → ℂ}
    (hK : Sym 1 K) (hF : Sym 1 F) {ψ : Sph → Sph} (hψc : Continuous ψ)
    (hψ : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → ψ (pt (K z)) = pt (F z))
    (hm : DifferentiableOn ℂ m H) (hmi : InjOn m H) (hmm : MapsTo m H H)
    (hmF : ∀ z ∈ ball (0 : ℂ) 1, 0 < z.im → m (K z) = F z)
    (hmat : ∀ x : ℝ, |x| < 1 → ((F x).re ∈ w.marks ↔ (K x).re ∈ v.marks) ∧
      ((F x).re ∉ w.marks → w.heights 4 (F x).re = v.heights 4 (K x).re))
    (hesc : ∀ᵐ c ∂chordal 4 v, ∀ p ∈ c.trace, p = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, p = pt (K z))
    (Φ : Fam 4 w) {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
    {h g : Ω' → HField} (hg : AEMeasurable g μ) (hlaw : μ.map g = v.field 4)
    (hgm : ∀ᵐ ω ∂μ, g ω = pull m (h ω)) (hgood : ∀ᵐ ω ∂μ, Φ.good (h ω)) :
    ∀ᵐ ω ∂μ, (graphPath 4 w (h ω)).run 1 = pole →
      ψ pole ∈ (graphPath 4 w (h ω)).trace := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  -- the change of coordinate and the second launch at every radius
  have hex : ∀ l, ∃ (n : ℕ) (T : ℂ → ℂ) (R : ℝ) (β : ℂ → ℝ), rad (1 / 4) l < R ∧ R ≤ 1 ∧ Sym R T ∧
      (∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = Φ.q l n z) ∧
      (∀ w ∈ closedBall (0 : ℂ) (rad 1 l), ∃ z ∈ ball (0 : ℂ) (rad (3 / 4) l), T z = w) ∧
      Lift (ball 0 R) (fun z => K (T z)) β ∧ (∀ x : ℝ, |x| < R → β x = 0) ∧
      ∀ᵐ f ∂v.field 4,
        Φ.G l n ((lau v (fun z => K (T z)) β).localField (nestOf l) 4 f) =
          (lau v (fun z => K (T z)) β).segment (nestOf l) (graphPath 4 v f) := by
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
    have hmat' : (lau w (Φ.q l n) (Φ.a l n)).matchesOn (nestOf l) 4
        (lau v (fun z => K (T z)) β) := by
      refine lau_matches hR haR ha0 hβ hβ0 4 fun x hx => ?_
      have hxR : |x| < R := hx.trans hR
      have hxb : (x : ℂ) ∈ ball (0 : ℂ) R := Sym.mem_ball_real.2 hxR
      obtain ⟨h1, h2⟩ := hTF x hxb
      have h3 := hT.real_eq hxR
      rw [h3] at h1 h2
      have h5 := hmat (T x).re (Sym.mem_ball_real.1 h1)
      rw [h2, ← h3] at h5
      exact h5
    exact ae_graph h4 hv.1
      (agree_other h4 h41 hvA hvB hmat' (Φ.meas l n) (Φ.agree l n)).1
  choose n T R β hR hR1 hT hTF hon hβ hβ0 hag using hex
  -- the path of the second field
  have hescg : ∀ᵐ f ∂v.field 4, ∀ p ∈ (graphPath 4 v f).trace,
      p = pole ∨ ∃ z ∈ ball (0 : ℂ) 1, p = pt (K z) := by
    have h2 := N15_6.hasLawOn_graphPath h4 hv.1
    rw [← h2.2] at hesc
    exact ae_of_ae_map h2.1 hesc
  have hgeo := ae_graph h4 hv.1 (N4_1.ae_paired_geom h4 hv.1)
  have hall := hescg.and (hgeo.and (ae_all_iff.2 hag))
  rw [← hlaw] at hall
  filter_upwards [ae_of_ae_map hg hall, hgood, hgm] with ω h1 h2 h3 hfin
  obtain ⟨hE0, ⟨he0, he⟩, hseg⟩ := h1
  obtain ⟨hd0, hd, hsegd⟩ := h2
  refine pole_mem hψc hK (rad_mono one_pos) (fun x hx => rad_exists hx) he0 hE0 hfin fun l => ?_
  have hQR : Sym (R l) (Φ.q l (n l)) := (Φ.sym l (n l)).mono (hT l).pos (hR1 l)
  have haR : Lift (ball 0 (R l)) (Φ.q l (n l)) (Φ.a l (n l)) :=
    lift_mono (Φ.lift l (n l)) (ball_subset_ball (hR1 l))
  have hE : Sym (R l) (fun z => K (T l z)) := hK.comp (hT l) fun z hz => (hTF l z hz).1
  refine tracks_of_segments hK hψ hQR (hT l) (rad_pos (by norm_num) l)
    (rad_lt (θ := 1 / 2) (by norm_num) l) (rad_lt (by norm_num) l) (hR l) (hTF l) (hon l) hw hv haR
    (hβ l) he0 he hd0 hd ?_
  have hread := read_pull (r₁ := rad (3 / 4) l) (r₃ := rad (1 / 4) l) hm hmi hmm hE
    ((rad_lt (θ := 1 / 4) (θ' := 1 / 2) (by norm_num) l).trans (hR l))
    (Q := Φ.q l (n l)) (fun z hz hi => by
      rw [← (hTF l z hz).2]
      exact hmF _ (hTF l z hz).1 ((hT l).up z hz hi)) w v (Φ.a l (n l)) (β l) (h ω)
  rw [← h3] at hread
  exact (hsegd l (n l)).symm.trans ((congrArg (Φ.G l (n l)) hread.symm).trans (hseg l))

end IGBlueprint.Lib.ExtWangWuLevel
