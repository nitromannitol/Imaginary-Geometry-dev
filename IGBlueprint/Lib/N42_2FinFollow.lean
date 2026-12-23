import IGBlueprint.Lib.N42_2FinMatch
import IGBlueprint.Lib.N42_2FinSeg
import IGBlueprint.Lib.N42_2FinField
import IGBlueprint.Lib.N5_2FinQ

/-!
# Node 42.2: the tip chord follows the old path as long as it is seen

`tip_follow`: for a retained state with the chart `f` and the past `q`, almost every pair of a tip
chord and its field has this property: whenever the field is the signed field `h'` read in the
chart from a good first field `h`, every part of the chord which stays over the seen set is, in the
inverted chart, an initial part of the old path of `h`.

The proof uses the local graph maps of the old word in a countable family of disc coordinates.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

/-- A point of the closed half plane over which the inverted chart is seen. -/
def Seen422 (f : SphereMap) (q : Curve) (p : Sph) : Prop :=
  ∃ ζ : ℂ, p = pt ζ ∧ (0 < ζ.im ∨ ζ.im = 0 ∧ (ζ.re = 0 ∨ Vis422 f q ζ.re))

variable {K : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ}

/-- The data of a pair of rational ends of the seen interval. -/
def Ends422 (f : SphereMap) (q : Curve) (j : ℚ × ℚ) : Prop :=
  0 < (j.1 : ℝ) ∧ 0 < (j.2 : ℝ) ∧ Vis422 f q (-j.1) ∧ Vis422 f q j.2

/-- **The launches of the tip chord at one window and one radius.** -/
theorem exists_launch (hK : 0 < K) (h41 : Local41 K) (hb : b.valid)
    (hFit : Fit (dual K) b u f q w l) (hf : Hol f) (hr0 : (b.innerWord K).ready)
    (hr1 : (innerOf K (l, w)).ready) (Φ : Fam K (b.innerWord K)) {S F : ℂ → ℂ} (hS : Sym 1 S)
    (hF : Sym 1 F) (hrel : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → inv422 f (pt (S z)) = pt (F z))
    (hvis : ∀ x : ℝ, |x| < 1 → x ≠ 0 → Vis422 f q (S x).re) (m : ℕ) :
    ∀ᵐ p ∂paired K (innerOf K (l, w)), p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h h' : HField, Read422 (dual K) f q h h' → Φ.good (signedIn (dual K) h) →
      p.2 = signedIn (dual K) h' → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) (rad 1 m), p.1.run t = pt (S z)) →
      ((p.1.part 0 T).map (inv422 f)).Prefix (graphPath K (b.innerWord K) (signedIn (dual K) h)) := by
  obtain ⟨n, T, R, hR, hR1, hT, hTF, hon⟩ := exists_pair (q := Φ.q m) (Φ.sym m)
    (Φ.dense m) hF (rad_pos le_rfl m) (rad_lt (θ := 3 / 4) (θ' := 1) (by norm_num) m)
    (rad_lt (θ := 1 / 4) (θ' := 3 / 4) (by norm_num) m) (rad_lt_one (by norm_num) m)
  have hE : Sym R (fun z => S (T z)) := hS.comp hT fun z hz => (hTF z hz).1
  obtain ⟨β, hβ, hβ0⟩ := hE.exists_lift
  have hQR : Sym R (Φ.q m n) := (Φ.sym m n).mono hT.pos hR1
  have haR : Lift (ball 0 R) (Φ.q m n) (Φ.a m n) := lift_mono (Φ.lift m n) (ball_subset_ball hR1)
  have ha0 : ∀ x : ℝ, |x| < R → Φ.a m n x = 0 := fun x hx => Φ.lift0 m n x (hx.trans_le hR1)
  have h1 := rad_pos (θ := 3 / 4) (by norm_num) m
  have h12 := rad_lt (θ := 1 / 2) (θ' := 3 / 4) (by norm_num) m
  have h23 := rad_lt (θ := 1 / 4) (θ' := 1 / 2) (by norm_num) m
  have hr3 := rad_pos (θ := 1 / 4) (by norm_num) m
  -- the common coordinate
  have hcom : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ z.im → inv422 f (pt (S (T z))) = pt (Φ.q m n z) :=
    fun z hz hi => by rw [hrel (T z) (hTF z hz).1 (hT.nonneg hz hi), (hTF z hz).2]
  have hcv : ∀ x : ℝ, |x| < R → x ≠ 0 → Vis422 f q (S (T x)).re := fun x hx hx0 => by
    have hxb := Sym.mem_ball_real.2 hx
    have h2 := (hTF x hxb).1
    rw [hT.real_eq hx] at h2 ⊢
    exact hvis _ (Sym.mem_ball_real.1 h2) fun h => hx0 (sym_re_zero hT hx h)
  have hvA : (lau (b.innerWord K) (Φ.q m n) (Φ.a m n)).valid (nestOf m) := lau_valid hQR hr3 hR hr0 haR
  have hvB : (lau (innerOf K (l, w)) (fun z => S (T z)) β).valid (nestOf m) :=
    lau_valid hE hr3 hR hr1 hβ
  have hmat : (lau (b.innerWord K) (Φ.q m n) (Φ.a m n)).matchesOn (nestOf m) K
      (lau (innerOf K (l, w)) (fun z => S (T z)) β) :=
    lau_matches hR haR ha0 hβ hβ0 K fun x hx =>
      tip_match hFit hb hK hQR hE (fun x hx => hcom x (Sym.mem_ball_real.2 hx)
        (Complex.ofReal_im x).ge) hcv (hx.trans hR)
  have hag := (agree_other hK h41 hvA hvB hmat (Φ.meas m n) (Φ.agree m n)).1
  filter_upwards [hag] with p hp hp0 hph h h' hRd hgood hph' T₁ hT₁ hin
  obtain ⟨g0, g1, g2⟩ := hgood
  have e1 : (lau (b.innerWord K) (Φ.q m n) (Φ.a m n)).localField (nestOf m) K (signedIn (dual K) h) =
      (lau (innerOf K (l, w)) (fun z => S (T z)) β).localField (nestOf m) K p.2 := by
    rw [hph']
    exact local_field hK hFit.geo hf hRd (r := rad (1 / 2) m) (h23.trans hR).le hQR hE haR ha0 hβ hβ0
      hcom hcv
  have e2 : (lau (b.innerWord K) (Φ.q m n) (Φ.a m n)).segment (nestOf m)
        (graphPath K (b.innerWord K) (signedIn (dual K) h)) =
      (lau (innerOf K (l, w)) (fun z => S (T z)) β).segment (nestOf m) p.1 := by
    rw [← g2 m n, e1, hp]
  refine segment_prefix hQR hE h1 h12 h23 hR hr0 hr1 haR hβ hp0 hph g0 g1 e2
    (fun z hz => hcom z (cdisk_sub_ball (h12.trans (h23.trans hR)) hz) hz.1) hT₁ fun t ht => ?_
  obtain ⟨z, hz, e⟩ := hin t ht
  obtain ⟨z', hz', e'⟩ := hon z hz
  exact ⟨z', hz', by rw [e, ← e']⟩

/-- **The tip chord follows the old path as long as it is seen.** -/
theorem tip_follow (hK : 0 < K) (h41 : Local41 K) (hb : b.valid)
    (hFit : Fit (dual K) b u f q w l) (hf : Hol f) (hr0 : (b.innerWord K).ready)
    (hr1 : (innerOf K (l, w)).ready) (Φ : Fam K (b.innerWord K)) :
    ∀ᵐ p ∂paired K (innerOf K (l, w)), p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h h' : HField, Read422 (dual K) f q h h' → Φ.good (signedIn (dual K) h) →
      p.2 = signedIn (dual K) h' → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, Seen422 f q (p.1.run t)) →
      ((p.1.part 0 T).map (inv422 f)).Prefix (graphPath K (b.innerWord K) (signedIn (dual K) h)) := by
  have hex : ∀ j : ℚ × ℚ, ∃ S F : ℂ → ℂ, Ends422 f q j → Sym 1 S ∧ Sym 1 F ∧
      (∀ z ∈ ball (0 : ℂ) 1, 0 ≤ z.im → inv422 f (pt (S z)) = pt (F z)) ∧
      (∀ x : ℝ, |x| < 1 → x ≠ 0 → Vis422 f q (S x).re) ∧
      ∀ ζ : ℂ, (0 < ζ.im ∨ ζ.im = 0 ∧ -(j.1 : ℝ) < ζ.re ∧ ζ.re < j.2) →
        ∃ z ∈ ball (0 : ℂ) 1, S z = ζ := fun j => by
    by_cases hj : Ends422 f q j
    · obtain ⟨S, F, h⟩ := slit_chart hFit.geo hf hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
      exact ⟨S, F, fun _ => h⟩
    · exact ⟨id, id, fun h => absurd h hj⟩
  choose S F hSF using hex
  have hall : ∀ᵐ p ∂paired K (innerOf K (l, w)), ∀ (j : ℚ × ℚ) (m : ℕ), Ends422 f q j →
      p.1.run 0 = pt 0 → p.1.trace ⊆ closure half →
      ∀ h h' : HField, Read422 (dual K) f q h h' → Φ.good (signedIn (dual K) h) →
      p.2 = signedIn (dual K) h' → ∀ T ∈ unitInterval,
      (∀ t ∈ Icc 0 T, ∃ z ∈ closedBall (0 : ℂ) (rad 1 m), p.1.run t = pt (S j z)) →
      ((p.1.part 0 T).map (inv422 f)).Prefix
        (graphPath K (b.innerWord K) (signedIn (dual K) h)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ?_
    by_cases hj : Ends422 f q j
    · obtain ⟨h1, h2, h3, h4, -⟩ := hSF j hj
      exact (exists_launch hK h41 hb hFit hf hr0 hr1 Φ h1 h2 h3 h4 m).mono fun p hp _ => hp
    · exact Eventually.of_forall fun p h => absurd h hj
  filter_upwards [hall] with p hp hp0 hph h h' hRd hgood hph' T hT hin
  -- the compact part of the chord
  set A : Set Sph := p.1.run '' Icc 0 T with hA
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn
    ((continuousOn_run p.1).mono (Icc_subset_Icc le_rfl hT.2))
  have hAp : ∀ x ∈ A, x ≠ pole := by
    rintro _ ⟨t, ht, rfl⟩ he
    obtain ⟨ζ, h1, -⟩ := hin t ht
    exact OnePoint.coe_ne_infty ζ (h1.symm.trans he)
  have hCc : IsCompact (value '' A) := hAc.image_of_continuousOn fun x hx =>
    (N4_5.continuousAt_value (hAp x hx)).continuousWithinAt
  have hCs : ∀ ζ ∈ value '' A, 0 < ζ.im ∨ ζ.im = 0 ∧ (ζ.re = 0 ∨ Vis422 f q ζ.re) := by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨ζ, h1, h2⟩ := hin t ht
    rw [h1]
    exact h2
  obtain ⟨a, c, ha, hc, va, vc, hw⟩ := exists_window hFit.geo hCc hCs
  have hj : Ends422 f q (a, c) := ⟨ha, hc, va, vc⟩
  obtain ⟨h1, -, -, -, h5⟩ := hSF (a, c) hj
  obtain ⟨r, -, hr1', hr⟩ := Sym.exists_radius h1 hCc fun ζ hζ => h5 ζ (hw ζ hζ)
  obtain ⟨m, hm⟩ := rad_exists hr1'
  refine hp (a, c) m hj hp0 hph h h' hRd hgood hph' T hT fun t ht => ?_
  obtain ⟨ζ, e1, -⟩ := hin t ht
  have hζ : ζ ∈ value '' A := ⟨p.1.run t, ⟨t, ht, rfl⟩, by rw [e1]; rfl⟩
  obtain ⟨z, hz, e2⟩ := hr ζ hζ
  exact ⟨z, ball_subset_closedBall (ball_subset_ball hm.le hz), by rw [e1, e2]⟩

end IGBlueprint.Lib.N42_2
