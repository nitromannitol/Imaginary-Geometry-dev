import IGBlueprint.Lib.N28_4Seeds
import IGBlueprint.Lib.N28_4Curves
import IGBlueprint.Lib.N28_4Coordinate
import IGBlueprint.Lib.N28_4Defs
import IGBlueprint.Lib.N28_4Least
import IGBlueprint.Lib.N24_4Stationary
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_3Final
import IGBlueprint.Lib.N27_3_SlitTransfer

/-! Node 28.4: Borel labels of the plane seeds which record equality of tails (IG 12092–12110).

The label of `z` is the first point of a dense sequence whose ray path has a common tail with the
ray path of `z`. The probability that two labels differ is unchanged by translations and by
positive dilations of the pair of seeds, hence constant along lines. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

open IGBlueprint.Lib.N24_5Ray IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-! ### A common tail as a relation between the two position functions -/

/-- The two position functions agree on half lines after an increasing change of clock. -/
def Clks (p q : ℝ → ℂ) : Prop :=
  ∃ (s t : ℝ) (χ : ℝ → ℝ), StrictMonoOn χ (Ici s) ∧ ContinuousOn χ (Ici s) ∧ χ s = t ∧
    EqOn (q ∘ χ) p (Ici s) ∧ Tendsto χ atTop atTop

theorem Clks.refl (p : ℝ → ℂ) : Clks p p :=
  ⟨0, 0, id, strictMonoOn_id, continuousOn_id, rfl, fun _ _ => rfl, tendsto_id⟩

theorem Clks.trans {p q r : ℝ → ℂ} (h1 : Clks p q) (h2 : Clks q r) : Clks p r := by
  obtain ⟨s, -, α, am, ac, -, ae, atop⟩ := h1
  obtain ⟨s', -, β, bm, bc, -, be, btop⟩ := h2
  obtain ⟨u₀, hu1, hu2⟩ :=
    ((atop.eventually_ge_atTop s').and (eventually_ge_atTop s)).exists
  have hsub : Ici u₀ ⊆ Ici s := Ici_subset_Ici.2 hu2
  have hmaps : MapsTo α (Ici u₀) (Ici s') := fun u hu =>
    le_trans hu1 (am.monotoneOn hu2 (hsub hu) hu)
  refine ⟨u₀, β (α u₀), β ∘ α, bm.comp (am.mono hsub) hmaps, bc.comp (ac.mono hsub) hmaps, rfl,
    fun u hu => ?_, btop.comp atop⟩
  have hb : r (β (α u)) = q (α u) := be (hmaps hu)
  show r (β (α u)) = p u
  rw [hb]
  exact ae (hsub hu)

theorem Clks.affine {p q : ℝ → ℂ} (h : Clks p q) (a b : ℂ) (d : ℝ) :
    Clks (fun u => a * p (u + d) + b) (fun u => a * q (u + d) + b) := by
  obtain ⟨s, -, χ, hm, hc, -, he, htop⟩ := h
  have hmaps : MapsTo (fun u => u + d) (Ici (s - d)) (Ici s) := fun u (hu : s - d ≤ u) => by
    show s ≤ u + d
    linarith
  refine ⟨s - d, χ (s - d + d) - d, fun u => χ (u + d) - d, ?_, ?_, rfl, ?_, ?_⟩
  · intro x hx y hy hxy
    have := hm (hmaps hx) (hmaps hy) (show x + d < y + d by linarith)
    show χ (x + d) - d < χ (y + d) - d
    linarith
  · exact (hc.comp (by fun_prop : Continuous fun u : ℝ => u + d).continuousOn hmaps).sub
      continuousOn_const
  · intro u hu
    have h1 : q (χ (u + d)) = p (u + d) := he (hmaps hu)
    show a * q (χ (u + d) - d + d) + b = a * p (u + d) + b
    rw [sub_add_cancel, h1]
  · have h1 := htop.comp (tendsto_atTop_add_const_right atTop d tendsto_id)
    exact (tendsto_atTop_add_const_right atTop (-d) h1).congr fun u => by
      simp [sub_eq_add_neg]

theorem clks_affine_iff {p q : ℝ → ℂ} {a : ℂ} (ha : a ≠ 0) (b : ℂ) (d : ℝ) :
    Clks (fun u => a * p (u + d) + b) (fun u => a * q (u + d) + b) ↔ Clks p q := by
  refine ⟨fun h => ?_, fun h => h.affine a b d⟩
  have h' : Clks (fun u => a⁻¹ * (a * p (u + -d + d) + b) + -(a⁻¹ * b))
      (fun u => a⁻¹ * (a * q (u + -d + d) + b) + -(a⁻¹ * b)) := h.affine a⁻¹ (-(a⁻¹ * b)) (-d)
  have e : ∀ f : ℝ → ℂ, (fun u => a⁻¹ * (a * f (u + -d + d) + b) + -(a⁻¹ * b)) = f := fun f => by
    funext u
    rw [neg_add_cancel_right, mul_add, inv_mul_cancel_left₀ ha, add_neg_cancel_right]
  rwa [e, e] at h'

/-- A ray path together with the tame passage which it runs through. -/
def PathRep (c : Curve) (p : ℝ → ℂ) : Prop :=
  ∃ a : Passage, Tame a ∧ a.pos = p ∧ ∃ g : ℝ → Sph, c = Curve.ofFun g ∧ ContinuousOn g I ∧
    (∀ u, g (sig u) = pt (p u)) ∧ g 1 = pole

theorem PathRep.sameTail_iff {c d : Curve} {p q : ℝ → ℂ} (hc : PathRep c p) (hd : PathRep d q) :
    c.sameTail d ↔ Clks p q := by
  obtain ⟨a, ha, rfl, g, rfl, hg, hga, hg1⟩ := hc
  obtain ⟨b, hb, rfl, h, rfl, hh, hhb, hh1⟩ := hd
  obtain ⟨φ, hφ⟩ := run_param_of_noPause hg (noPause_of_sig ha hga)
  obtain ⟨χ, hχ⟩ := run_param_of_noPause hh (noPause_of_sig hb hhb)
  constructor
  · rintro ⟨r, hr, q', hq, heq⟩
    have := clk_of_tailPair ha hb hg hh hga hhb hφ hχ (r := ⟨r, hr.1.le, hr.2.le⟩)
      (q := ⟨q', hq.1.le, hq.2.le⟩) ⟨hr, hq, heq⟩
    exact ⟨_, _, this⟩
  · rintro ⟨s, t, ψ, hm, hc, hs, he, htop⟩
    have h := tail_pair_of_clock ha hg hh hga hhb hg1 hh1 hm hc hs he htop hφ hχ
      (r := φ.symm ⟨sig s, sig_mem s⟩) (q := χ.symm ⟨sig t, sig_mem t⟩) (by simp) (by simp)
    exact ⟨_, h.1, _, h.2.1, h.2.2⟩

theorem PathRep.refl {c : Curve} {p : ℝ → ℂ} (hc : PathRep c p) : c.sameTail c :=
  (hc.sameTail_iff hc).2 (Clks.refl p)

theorem PathRep.trans {c d e : Curve} {p q r : ℝ → ℂ} (hc : PathRep c p) (hd : PathRep d q)
    (he : PathRep e r) (h1 : c.sameTail d) (h2 : d.sameTail e) : c.sameTail e :=
  (hc.sameTail_iff he).2 (((hc.sameTail_iff hd).1 h1).trans ((hd.sameTail_iff he).1 h2))

/-! ### The path of an entrance ray moved to a seed -/

theorem limitPath_sequence {e : PlaneRay} (hgen : e.generated) (hcont : Continuous e.η)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (i : ℤ) (z : ℂ) :
    Ray.limitPath ⊤ z ((e.addIndex i).sequence) =
      Curve.ofFun (fun t => translate z (pathFun e t)) := by
  set X : Ray := (e.addIndex i).sequence with hi
  have htop : around ⊤ z = (⊤ : Window) := if_pos rfl
  have hgeo : Ray.geometry ⊤ z X =
      fun n => (e.prefixTo (e.exitTime (exhauster ⊤ n))).map (translate z) := by
    funext n
    show (Ray.code (around ⊤ z) X n).map (translate z) = _
    rw [htop, hi, N26_3.plane_paths hgen hcont i n]
    rfl
  have hd : directedLimit atTop (Ray.geometry ⊤ z X) (e.path.map (translate z)) := by
    rw [hgeo]
    exact tendsto_map_prefix hgen ht (N5_2.continuous_translate z)
      (tendsto_exitTime hgen hcont (hgen 0).1)
  have hd' : directedLimit atTop (Ray.geometry ⊤ z X) (Ray.limitPath ⊤ z X) :=
    Classical.epsilon_spec (p := fun c => directedLimit atTop (Ray.geometry ⊤ z X) c) ⟨_, hd⟩
  have heq : Ray.limitPath ⊤ z X = e.path.map (translate z) := by
    refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
    have := Tendsto.add hd' hd
    rw [add_zero] at this
    exact ge_of_tendsto' this fun n => dist_triangle_left _ _ _
  have hcp := continuous_pathFun hgen ht
  rw [heq, path_eq, N5_2.map_ofFun hcp.continuousOn (N5_2.continuous_translate z)]
  rfl

/-- The properties of an entrance ray which the passage needs. -/
def Nice (e : PlaneRay) : Prop :=
  e.generated ∧ Continuous e.η ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
    N29_1.LogProps e ∧ Continuous e.tipLog

theorem pathRep_ray {e : PlaneRay} (he : Nice e) (i : ℤ) (z : ℂ) (k θ : ℝ) :
    PathRep (Ray.limitPath ⊤ z ((e.addIndex i).sequence)) (fun t => e.η t + z) := by
  obtain ⟨hg, hcont, ht, hL, hc⟩ := he
  obtain ⟨hapos, ha, -⟩ := ray_passage hg ht hL hc (rfl : (e.addIndex i).sequence = _) z k θ
  refine ⟨_, ha, hapos, fun t => translate z (pathFun e t), limitPath_sequence hg hcont ht i z,
    ((N5_2.continuous_translate z).comp (continuous_pathFun hg ht)).continuousOn,
    fun u => ?_, ?_⟩
  · show translate z (pathFun e (sig u)) = _
    rw [pathFun_sig]
    rfl
  · have : pathFun e 1 = pole := by
      unfold pathFun
      rw [if_neg (by norm_num), if_neg (lt_irrefl _)]
    show translate z (pathFun e 1) = pole
    rw [this]
    rfl

theorem ae_entrance_nice {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ y ∂entrance p, Nice y.1 := by
  have hE : IsEntrance p (entrance p) := Classical.epsilon_spec (n21_2 p hp).2
  have hadm : ∀ᵐ y ∂entrance p, y.1.admissible := hE.2.1.2.2.1
  have hsrc : ∀ᵐ y ∂p.rayLaw, Tendsto y.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps y ∧ Continuous y.tipLog := by
    filter_upwards [(n20_1 p.q p.ρ p.μ hp.1 hp.2).2, N29_1.ae_logProps hp hq,
      N29_1.ae_continuous_tipLog hp hq] with y h2 h3 h4
    exact ⟨N24_5.tendsto_cobounded_of_pt h2, h3, h4⟩
  have hent : ∀ᵐ y ∂entrance p, Tendsto y.1.η atTop (Bornology.cobounded ℂ) ∧
      N29_1.LogProps y.1 ∧ Continuous y.1.tipLog :=
    ae_of_ae_map measurable_fst.aemeasurable ((N24_5.map_fst_entrance hp).symm ▸ hsrc)
  filter_upwards [hadm, hent] with y hy h
  exact ⟨fun T => (hy.2 T).1, (N21_3.admissible_cont hy).1.2, h⟩

theorem ae_nice_of_law {p : Seed} (hp : p.good) (hq : p.q < 4) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {e : Ω → PlaneRay} {G : Ω → WPField p.r}
    (hl : HasLawOn P (fun x => (e x, G x)) (entrance p)) : ∀ᵐ x ∂P, Nice (e x) := by
  have h1 := ae_entrance_nice hp hq
  rw [← hl.2] at h1
  exact ae_of_ae_map hl.1 h1

theorem ae_aligned_of_law {p : Seed} (hp : p.good) (hq : p.q < 4) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → Fld ⊤}
    (hl : HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p)) :
    ∀ᵐ x ∂P, ∃ j : ℤ, ((e x).addIndex j).aligned p (H x) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have h1 := (ae_entrance_nice hp hq).and (N28_3.ae_entrance_aligned hp)
  rw [← hl.2] at h1
  filter_upwards [ae_of_ae_map hl.1 h1] with x ⟨hn, j, hj⟩
  set m : ℤ := -⌊H x (unitTest ⊤) / p.r⌋ with hm
  have hrepG : (reduceField p.r (H x)).rep = shift (H x) ((m : ℝ) * p.r) :=
    N21_2.rep_reduce hr (H x)
  have hj' : ((e x).addIndex j).aligned p (shift (H x) ((m : ℝ) * p.r)) := hrepG ▸ hj
  have hf0 := (N24_5Ray.atTip_of_generated hn.1 0).1
  have h := N29_1.aligned_add_int hf0 hj' (-m)
  rw [N21_2.shift_shift] at h
  have h0 : (m : ℝ) * p.r + (((-m : ℤ)) : ℝ) * p.r = 0 := by push_cast; ring
  rw [h0, N21_2.shift_zero] at h
  exact ⟨j + -m, h⟩

/-! ### Affine maps of the plane field -/

theorem reduce_shift_int (r : ℝ) (H : Fld ⊤) (n : ℤ) :
    reduceField r (shift H ((n : ℝ) * r)) = reduceField r H :=
  Quot.sound ⟨-n, by
    rw [N21_2.shift_shift]
    push_cast
    rw [show (n : ℝ) * r + -(n : ℝ) * r = 0 by ring, N21_2.shift_zero]⟩

theorem reduce_pullAdd_rep {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgi : Function.Injective g) (b : ℝ) (x : Fld ⊤) :
    reduceField r (pullAdd ⊤ g (fun _ => b) (reduceField r x).rep) =
      reduceField r (pullAdd ⊤ g (fun _ => b) x) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (reduceField r x).rep = shift x ((m : ℝ) * r) :=
    ⟨_, N21_2.rep_reduce hr x⟩
  rw [hm, N21_2.pullAdd_shift_window (V := ⊤) (U := ⊤) hg.differentiableOn hgi.injOn
    (fun _ _ => trivial) continuousOn_const, reduce_shift_int]

theorem reduce_pullAdd_two {r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hfi : Function.Injective f) (hg : Differentiable ℂ g) (hgi : Function.Injective g)
    (a b : ℝ) (h : Fld ⊤) :
    reduceField r (pullAdd ⊤ g (fun _ => b) (reduceField r (pullAdd ⊤ f (fun _ => a) h)).rep) =
      reduceField r (pullAdd ⊤ (f ∘ g) (fun _ => a + b) h) := by
  rw [reduce_pullAdd_rep hr hg hgi,
    N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := ⊤) hf.differentiableOn hfi.injOn
      (fun _ _ => trivial) continuousOn_const hg.differentiableOn hgi.injOn (fun _ _ => trivial)
      continuousOn_const]

/-- The regular field seen through `v ↦ a (v + κ)`. -/
def affineField (r : ℝ) (a κ : ℂ) (f : Fld ⊤) : Fld ⊤ :=
  (((reduceField r f).inChart ⊤ (fun z => a * z) (fun _ => 0)).inChart ⊤
    (fun z => z + κ) (fun _ => 0)).rep

theorem affine_preserving {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ≠ 0) (κ : ℂ) :
    MeasurePreserving (affineField r a κ) ((wpField r).map ModField.rep)
      ((wpField r).map ModField.rep) := by
  have hrep := N21_2.measurable_rep hr
  have h1 : MeasurePreserving (reduceField r) ((wpField r).map ModField.rep) (wpField r) := by
    refine ⟨N21_2.measurable_reduce r, ?_⟩
    rw [Measure.map_map (N21_2.measurable_reduce r) hrep]
    have : reduceField r ∘ (ModField.rep : WPField r → Fld ⊤) = id :=
      funext (N21_2.reduce_rep hr)
    rw [this, Measure.map_id]
  have h2 : MeasurePreserving (ModField.rep : WPField r → Fld ⊤) (wpField r)
      ((wpField r).map ModField.rep) := ⟨hrep, rfl⟩
  exact h2.comp ((move_preserving κ 0 hr).comp ((N24_4.scale_preserving ha 0 hr).comp h1))

theorem reduce_move_affine {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : a ≠ 0) (κ w : ℂ) (c : ℝ)
    (f : Fld ⊤) :
    reduceField r (moveField ⊤ w c (affineField r a κ f)) =
      reduceField r (pullAdd ⊤ (fun u => a * (u + w + κ)) (fun _ => c) f) := by
  have d1 : Differentiable ℂ (fun z : ℂ => a * z) := differentiable_id.const_mul a
  have i1 : Function.Injective (fun z : ℂ => a * z) := mul_right_injective₀ ha
  have d2 : ∀ v : ℂ, Differentiable ℂ (fun z : ℂ => z + v) := fun v => differentiable_id.add_const v
  have i2 : ∀ v : ℂ, Function.Injective (fun z : ℂ => z + v) := fun v => add_left_injective v
  have h1 : (reduceField r f).inChart ⊤ (fun z => a * z) (fun _ => 0) =
      reduceField r (pullAdd ⊤ (fun z => a * z) (fun _ => 0) f) :=
    reduce_pullAdd_rep hr d1 i1 0 f
  have h2 : ((reduceField r f).inChart ⊤ (fun z => a * z) (fun _ => 0)).inChart ⊤
        (fun z => z + κ) (fun _ => 0) =
      reduceField r (pullAdd ⊤ ((fun z => a * z) ∘ fun z => z + κ) (fun _ => 0 + 0) f) := by
    rw [h1]
    exact reduce_pullAdd_two hr d1 i1 (d2 κ) (i2 κ) 0 0 f
  show reduceField r (pullAdd ⊤ (fun z => z + w) (fun _ => c) (affineField r a κ f)) = _
  unfold affineField
  rw [h2, reduce_pullAdd_two hr (f := (fun z => a * z) ∘ fun z => z + κ) (g := fun z => z + w)
    (d1.comp (d2 κ)) (i1.comp (i2 κ)) (d2 w) (i2 w)]
  simp only [add_zero, zero_add]
  rfl

/-! ### Seeds -/

/-- The conclusion of `exists_seed_ray` for one seed. -/
def SeedSpec (k θ : ℝ) (z : ℂ) (S : Fld ⊤ → Ray) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld ⊤),
    HasLawOn P h (Gauge.planeLaw (.turns (Seed.flow k 0 0).r) (⊤ : Window)) →
    ∃ e : Ω → PlaneRay,
      (HasLawOn P (fun x => (e x, reduceField (Seed.flow k 0 0).r
          (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)))) (entrance (Seed.flow k 0 0)) ∧
        ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned (Seed.flow k 0 0)
            (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)) ∧
          S (h x) = ((e x).addIndex i).sequence) ∧
      ∀ X : Ω → Ray,
        (∃ e' : Ω → PlaneRay,
          HasLawOn P (fun x => (e' x, reduceField (Seed.flow k 0 0).r
            (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)))) (entrance (Seed.flow k 0 0)) ∧
          ∀ᵐ x ∂P, ∃ i : ℤ, ((e' x).addIndex i).aligned (Seed.flow k 0 0)
              (moveField ⊤ z (θ * (Seed.flow k 0 0).σ) (h x)) ∧
            X x = ((e' x).addIndex i).sequence) →
        ∀ᵐ x ∂P, X x = S (h x)

/-- The sample of a seed on the canonical field space is a nice ray. -/
theorem seed_nice {k θ : ℝ} (hk : flowing k) {z : ℂ} {S : Fld ⊤ → Ray} (hS : SeedSpec k θ z S) :
    ∀ᵐ f ∂(wpField (Seed.flow k 0 0).r).map ModField.rep,
      ∃ (e : PlaneRay) (i : ℤ), Nice e ∧ S f = (e.addIndex i).sequence := by
  obtain ⟨hp, -, -, -⟩ := flow_graph hk
  have hr : 0 < (Seed.flow k 0 0).r := N21_2.seed_r_pos hp
  have hid : HasLawOn ((wpField (Seed.flow k 0 0).r).map ModField.rep) id
      (Gauge.planeLaw (.turns (Seed.flow k 0 0).r) (⊤ : Window)) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, plane_law_eq hr]⟩
  obtain ⟨e, ⟨he, hal⟩, -⟩ := hS (Fld ⊤) _ id hid
  filter_upwards [hal, ae_nice_of_law hp hk.2 he] with f ⟨i, _, hi⟩ hn
  exact ⟨e f, i, hn, hi⟩

/-- Under `v ↦ λ v + κ` of the seed, and the matching change of the field, the path of the seed
changes by the same map with a shift of clock. -/
theorem seed_cov {k θ : ℝ} (hk : flowing k) {S : ℂ → Fld ⊤ → Ray}
    (hS : ∀ z, SeedSpec k θ z (S z)) {lam : ℝ} (hlam : 0 < lam) (κ v : ℂ) :
    ∀ᵐ f ∂(wpField (Seed.flow k 0 0).r).map ModField.rep,
      ∃ p : ℝ → ℂ, PathRep (Ray.limitPath ⊤ v (S v f)) p ∧
        PathRep (Ray.limitPath ⊤ ((lam : ℂ) * v + κ)
            (S ((lam : ℂ) * v + κ)
              (affineField (Seed.flow k 0 0).r (lam : ℂ)⁻¹ (-κ) f)))
          (fun u => (lam : ℂ) * p (u + -Real.log lam) + κ) := by
  obtain ⟨hp, -, -, -⟩ := flow_graph hk
  set p := Seed.flow k 0 0 with hpdef
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hq : p.q < 4 := hk.2
  have hlam0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have ha : (lam : ℂ)⁻¹ ≠ 0 := inv_ne_zero hlam0
  set μ : Measure (Fld ⊤) := (wpField p.r).map ModField.rep with hμ
  set T : Fld ⊤ → Fld ⊤ := affineField p.r (lam : ℂ)⁻¹ (-κ) with hTdef
  have hT : MeasurePreserving T μ μ := affine_preserving hr ha (-κ)
  set c := θ * p.σ with hc
  set w : ℂ := (lam : ℂ) * v + κ with hw
  set d : ℝ := -Real.log lam with hd
  have hplane : Gauge.planeLaw (.turns p.r) (⊤ : Window) = μ := plane_law_eq hr
  have hid : HasLawOn μ id (Gauge.planeLaw (.turns p.r) (⊤ : Window)) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, hplane]⟩
  have hTlaw : HasLawOn μ T (Gauge.planeLaw (.turns p.r) (⊤ : Window)) :=
    ⟨hT.measurable.aemeasurable, by rw [hT.map_eq, hplane]⟩
  obtain ⟨e, ⟨he, hal⟩, -⟩ := hS v (Fld ⊤) μ id hid
  set e' : Fld ⊤ → PlaneRay := fun f => (e f).viewedAt d with he'def
  have hexpd : Real.exp d = lam⁻¹ := by rw [hd, Real.exp_neg, Real.exp_log hlam]
  have hb : p.b = 0 := rfl
  have hres : ∀ f : Fld ⊤, N24_4.rescale p d (e f, reduceField p.r (moveField ⊤ v c (id f))) =
      (e' f, reduceField p.r (moveField ⊤ w c (T f))) := by
    intro f
    refine Prod.ext rfl ?_
    have h1 : (reduceField p.r (moveField ⊤ v c f)).inChart ⊤
          (fun z => (Real.exp d : ℂ) * z) (fun _ => -p.b * d) =
        reduceField p.r (pullAdd ⊤ ((fun z => z + v) ∘ fun z => (Real.exp d : ℂ) * z)
          (fun _ => c + -p.b * d) f) :=
      reduce_pullAdd_two hr (differentiable_id.add_const v) (add_left_injective v)
        (differentiable_id.const_mul (Real.exp d : ℂ))
        (mul_right_injective₀ (by exact_mod_cast (Real.exp_pos d).ne')) c (-p.b * d) f
    have h2 := reduce_move_affine hr ha (-κ) w c f
    show (reduceField p.r (moveField ⊤ v c f)).inChart ⊤
        (fun z => (Real.exp d : ℂ) * z) (fun _ => -p.b * d) = _
    rw [h1, h2]
    have hfun : ((fun z => z + v) ∘ fun z => (Real.exp d : ℂ) * z) =
        fun u => (lam : ℂ)⁻¹ * (u + w + -κ) := by
      funext u
      show (Real.exp d : ℂ) * u + v = (lam : ℂ)⁻¹ * (u + w + -κ)
      rw [hexpd, hw, show u + ((lam : ℂ) * v + κ) + -κ = u + (lam : ℂ) * v by ring, mul_add,
        inv_mul_cancel_left₀ hlam0, Complex.ofReal_inv]
    rw [hfun, hb]
    simp only [neg_zero, zero_mul, add_zero]
  have he' : HasLawOn μ (fun f => (e' f, reduceField p.r (moveField ⊤ w c (T f))))
      (entrance p) := by
    have hfun : (fun f => (e' f, reduceField p.r (moveField ⊤ w c (T f)))) =
        N24_4.rescale p d ∘ fun f => (e f, reduceField p.r (moveField ⊤ v c (id f))) :=
      funext fun f => (hres f).symm
    have hst := N24_4.stationary hp d
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hst.measurable.comp_aemeasurable he.1
    · rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hst.measurable.aemeasurable he.1, he.2,
        hst.map_eq]
  set X : Fld ⊤ → Ray := fun f =>
    if h : ∃ j : ℤ, ((e' f).addIndex j).aligned p (moveField ⊤ w c (T f))
    then ((e' f).addIndex h.choose).sequence else S w (T f) with hX
  have hXal : ∀ᵐ f ∂μ, ∃ j : ℤ, ((e' f).addIndex j).aligned p (moveField ⊤ w c (T f)) ∧
      X f = ((e' f).addIndex j).sequence := by
    filter_upwards [ae_aligned_of_law hp hq he'] with f hf
    refine ⟨hf.choose, hf.choose_spec, ?_⟩
    rw [hX]
    exact dif_pos hf
  obtain ⟨-, -, huniq⟩ := hS w (Fld ⊤) μ T hTlaw
  have hXS := huniq X ⟨e', he', hXal⟩
  filter_upwards [hal, hXal, hXS, ae_nice_of_law hp hq he, ae_nice_of_law hp hq he'] with
    f ⟨i, _, hi⟩ ⟨j, _, hj⟩ hXf hn hn'
  have hi' : S v f = ((e f).addIndex i).sequence := hi
  refine ⟨fun t => (e f).η t + v, ?_, ?_⟩
  · rw [hi']
    exact pathRep_ray hn i v k θ
  · have h := pathRep_ray hn' j w k θ
    rw [← hj, hXf] at h
    have hfun : (fun t => (e' f).η t + w) =
        fun u => (lam : ℂ) * ((e f).η (u + d) + v) + κ := by
      funext u
      show (Real.exp (-d) : ℂ) * (e f).η (u + d) + w = _
      have : Real.exp (-d) = lam := by rw [hd, neg_neg, Real.exp_log hlam]
      rw [this, hw]
      ring
    rwa [hfun] at h

/-! ### Fresh times -/

/-- A tame passage which starts at a point has a whole interval of fresh times: just before and
after the first exit from a disk around that point. -/
theorem exists_fresh_interval {a : Passage} (ha : Tame a) {z : ℂ}
    (hbot : Tendsto a.pos atBot (𝓝 z)) : ∃ r u v, r < u ∧ u < v ∧ a.freshInterval r v := by
  set R : ℝ → ℝ := fun s => ‖a.pos s - z‖ with hR
  have hRc : Continuous R := (ha.cont.sub continuous_const).norm
  set S : Set ℝ := {s | 1 ≤ R s} with hSdef
  have hScl : IsClosed S := isClosed_le continuous_const hRc
  have hSne : S.Nonempty := by
    obtain ⟨t, ht⟩ := (ha.proper.eventually_ge_atTop (‖z‖ + 1)).exists
    refine ⟨t, ?_⟩
    have := norm_sub_norm_le (a.pos t) z
    show (1 : ℝ) ≤ ‖a.pos t - z‖
    linarith
  obtain ⟨T, hT⟩ : ∃ T, ∀ t ≤ T, R t < 1 / 2 := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 hbot).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    exact eventually_atBot.1 h
  have hSbdd : BddBelow S := by
    refine ⟨T, fun s (hs : 1 ≤ R s) => ?_⟩
    by_contra h
    have := hT s (not_le.1 h).le
    linarith
  set s₀ := sInf S with hs₀
  have hs₀S : 1 ≤ R s₀ := hScl.csInf_mem hSne hSbdd
  obtain ⟨d, hd, -, -, hinj, -⟩ := ha.arcs s₀
  obtain ⟨M, hM1, hM⟩ : ∃ M, M < 1 ∧ ∀ u ≤ s₀ - d / 2, R u ≤ M := by
    by_cases hK : T ≤ s₀ - d / 2
    · obtain ⟨u₁, hu₁, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hK) hRc.continuousOn
      have hlt : R u₁ < 1 := by
        by_contra h
        have hu : u₁ ∈ S := not_lt.1 h
        have := csInf_le hSbdd hu
        have := hu₁.2
        linarith
      refine ⟨max (1 / 2) (R u₁), max_lt (by norm_num) hlt, fun u hu => ?_⟩
      by_cases hu' : u ≤ T
      · exact (hT u hu').le.trans (le_max_left _ _)
      · exact le_trans (hmax ⟨(not_le.1 hu').le, hu⟩) (le_max_right _ _)
    · refine ⟨1 / 2, by norm_num, fun u hu => (hT u ?_).le⟩
      linarith [not_le.1 hK]
  obtain ⟨η, hη, hηR⟩ : ∃ η > 0, ∀ ⦃s⦄, dist s s₀ < η → M < R s :=
    Metric.eventually_nhds_iff.1
      (hRc.continuousAt.eventually (lt_mem_nhds (hM1.trans_le hs₀S)))
  set ε₀ := min (η / 2) (d / 4) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (by linarith)
  have hε₀η : ε₀ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₀d : ε₀ ≤ d / 4 := min_le_right _ _
  refine ⟨s₀ - ε₀, s₀, s₀ + ε₀, by linarith, by linarith, by linarith,
    fun s _ => by rw [ha.all]; trivial, fun s hs => ?_⟩
  refine ⟨ha.arcs s, ⟨by rw [ha.all]; trivial, mem_Iic.2 le_rfl⟩, fun N hN hcl => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hsub : a.pos '' ((a.I ∩ Iic s) \ N) ⊆
      Metric.closedBall z M ∪ a.pos '' Icc (s₀ - d / 2) (s - ε) := by
    rintro _ ⟨u, ⟨⟨-, (hus : u ≤ s)⟩, huN⟩, rfl⟩
    have hu : u ≤ s - ε := by
      by_contra h
      apply huN
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [not_le.1 h]
      · linarith
    by_cases h : u ≤ s₀ - d / 2
    · left
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hM u h
    · exact Or.inr ⟨u, ⟨(not_le.1 h).le, hu⟩, rfl⟩
  have hmem := closure_minimal hsub
    (Metric.isClosed_closedBall.union (isCompact_Icc.image ha.cont).isClosed) hcl
  have hsd : dist s s₀ < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  rcases hmem with h | ⟨u, hu, hup⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at h
    exact absurd (hηR hsd) (not_lt.2 h)
  · have hu' : u ∈ Icc (s₀ - d) (s₀ + d) :=
      ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
    have hs' : s ∈ Icc (s₀ - d) (s₀ + d) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := hinj hu' hs' hup
    linarith [hu.2]

/-! ### The labels -/

/-- The label classes in the canonical plane background. -/
theorem classes_plane (k θ : ℝ) (hk : flowing k) (hpair : PairLaw k θ) :
    ∃ L : ℂ → Fld (Background.plane (Seed.flow k 0 0).r).U → ℕ,
      Classes k θ (Background.plane (Seed.flow k 0 0).r) L := by
  obtain ⟨hp, -, -, -⟩ := flow_graph hk
  have hr : 0 < (Seed.flow k 0 0).r := N21_2.seed_r_pos hp
  set b : Background := Background.plane (Seed.flow k 0 0).r with hbdef
  set μ : Measure (Fld ⊤) := (wpField (Seed.flow k 0 0).r).map ModField.rep with hμ
  have hlawb : b.law = μ := by
    show (if (⊤ : Window) = ⊤ then _ else _) = _
    rw [if_pos rfl]
    exact plane_law_eq hr
  haveI : IsProbabilityMeasure μ := by
    have h1 : IsProbabilityMeasure (wpField (Seed.flow k 0 0).r) :=
      (Classical.epsilon_spec (N21_2.exists_isWPField hr)).1
    exact (Measure.isProbabilityMeasure_map_iff (N21_2.measurable_rep hr).aemeasurable).2 h1
  have hfit : b.fits (.flow k 0 0) := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    show IsConnected ((⊤ : Window) : Set ℂ)
    rw [N24_5.coe_top_window]
    exact isConnected_univ
  have hlaw : HasLawOn μ id b.law := ⟨aemeasurable_id, Measure.map_id.trans hlawb.symm⟩
  choose S hSm hS using fun v : ℂ => exists_seed_ray hk v θ
  have hspec : ∀ v, SeedSpec k θ v (S v) := hS
  have hsample : ∀ v, RaySample b (.flow k 0 0) μ v θ id (S v) := by
    intro v
    refine ⟨trivial, (hSm v).aemeasurable, ?_⟩
    change if (⊤ : Window) = ⊤ then _ else _
    rw [if_pos rfl]
    obtain ⟨e, ⟨he, hal⟩, -⟩ := hspec v (Fld ⊤) μ id
      ⟨aemeasurable_id, by rw [Measure.map_id, plane_law_eq hr]⟩
    exact ⟨e, he, hal⟩
  have hrec : ∀ v, Recovers μ (id : Fld ⊤ → Fld ⊤) (fun f => Ray.geometry ⊤ v (S v f)) :=
    fun v => coordinate_plane (m := fun _ => 0) (g := .turns (Seed.flow k 0 0).r) hk
      aemeasurable_id (hsample v)
  choose F hFm hFe using fun v => (hrec v).2
  set C : ℂ → Fld ⊤ → Curve := fun v f => CurveMeas.limitCurve (F v f) with hC
  have hCm : ∀ v, Measurable (C v) := fun v => CurveMeas.measurable_limitCurve.comp (hFm v)
  have hCe : ∀ v, ∀ᵐ f ∂μ, C v f = Ray.limitPath ⊤ v (S v f) := by
    intro v
    filter_upwards [hFe v] with f hf
    have h : F v f = Ray.geometry ⊤ v (S v f) := hf
    show CurveMeas.limitCurve (F v f) = CurveMeas.limitCurve (Ray.geometry ⊤ v (S v f))
    rw [h]
  have hrep : ∀ v, ∀ᵐ f ∂μ, ∃ p, PathRep (C v f) p := by
    intro v
    filter_upwards [hCe v, seed_nice hk (hspec v)] with f h1 ⟨e, i, hn, hi⟩
    rw [h1, hi]
    exact ⟨_, pathRep_ray hn i v k θ⟩
  set q : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with hq
  set L : ℂ → Fld ⊤ → ℕ := fun z f => sInf {i : ℕ | (C (q i) f).sameTail (C z f)} with hL
  have hmT : ∀ a c, MeasurableSet {f | (C a f).sameTail (C c f)} := fun a c =>
    measurableSet_sameTail.preimage ((hCm a).prodMk (hCm c))
  have hLm : ∀ z, Measurable (L z) := by
    intro z
    refine measurable_to_countable' fun n => ?_
    have hset : L z ⁻¹' {n} =
        ({f | (C (q n) f).sameTail (C z f)} ∩
            ⋂ m, ⋂ _ : m < n, {f | (C (q m) f).sameTail (C z f)}ᶜ) ∪
          ({_f | n = 0} ∩ ⋂ m, {f | (C (q m) f).sameTail (C z f)}ᶜ) := by
      ext f
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter,
        mem_compl_iff, mem_setOf_eq]
      by_cases h : ∃ i, (C (q i) f).sameTail (C z f)
      · have hmem : (C (q (L z f)) f).sameTail (C z f) := Nat.sInf_mem h
        constructor
        · rintro rfl
          exact Or.inl ⟨hmem, fun m hm => Nat.notMem_of_lt_sInf hm⟩
        · rintro (⟨hn, hlt⟩ | ⟨-, hall⟩)
          · exact le_antisymm (Nat.sInf_le hn) (le_of_not_gt fun h' => hlt _ h' hmem)
          · exact (hall _ hmem).elim
      · have h0 : L z f = 0 := by
          have : {i : ℕ | (C (q i) f).sameTail (C z f)} = ∅ :=
            eq_empty_iff_forall_notMem.2 fun i hi => h ⟨i, hi⟩
          rw [hL]
          simp only [this, Nat.sInf_empty]
        rw [h0]
        constructor
        · intro hn
          exact Or.inr ⟨hn.symm, fun m hm => h ⟨m, hm⟩⟩
        · rintro (⟨hn, -⟩ | ⟨hn, -⟩)
          · exact (h ⟨n, hn⟩).elim
          · exact hn.symm
    rw [hset]
    exact ((hmT _ _).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (hmT _ _).compl)).union ((MeasurableSet.const _).inter
        (MeasurableSet.iInter fun m => (hmT _ _).compl))
  have hex : ∀ v, ∀ᵐ f ∂μ, ∃ i, (C (q i) f).sameTail (C v f) := by
    intro v
    by_cases hv : v ∈ range q
    · obtain ⟨i, rfl⟩ := hv
      filter_upwards [hrep (q i)] with f ⟨p, hp'⟩
      exact ⟨i, hp'.refl⟩
    set z' : ℕ → ℂ := fun n => Nat.casesOn n v q with hz'
    set γ : Fld ⊤ → ℕ → Ray := fun f n => S (z' n) f with hγ
    have hfam : OrdinaryFamily b k μ z' (fun _ => θ) id γ := by
      refine ⟨hk, hfit, inferInstance, hlaw, fun n => hsample (z' n), ?_⟩
      exact N27_4.independentOver_of_comp (F := γ) measurable_id
        (measurable_pi_iff.2 fun n => hSm (z' n))
    have hdense : denseList b.U (fun i => z' (i + 1)) := by
      refine ⟨fun _ _ => trivial, fun w _ => ?_⟩
      have h : closure (range q) = univ := (TopologicalSpace.denseRange_denseSeq ℂ).closure_range
      show w ∈ closure (range q)
      rw [h]
      trivial
    have hshort := (N27_3.n27_3_of_transfer k hk (N27_3.slitTransfer k hk)).1 b μ z' θ id γ
      hfam hdense
    have hpl : ∀ᵐ f ∂μ, ∀ n, Permanent k θ v (q n) (S v f) (S (q n) f) :=
      ae_all_iff.2 fun n => hpair b μ id hfit rfl inferInstance hlaw v (q n) (S v) (S (q n))
        (fun h => hv ⟨n, h.symm⟩) (hsample v) (hsample (q n))
    filter_upwards [hshort, hpl, seed_nice hk (hspec v), hCe v, ae_all_iff.2 fun n => hCe (q n),
      ae_all_iff.2 fun n => hrep (q n), hrep v] with f hsh hP ⟨e, i, hn, hi⟩ hcv hcq hrq hrv
    obtain ⟨hg, -, ht, hLp, hc⟩ := hn
    obtain ⟨-, ha, hbot⟩ := ray_passage hg ht hLp hc hi v k θ
    obtain ⟨r, u, w, hru, huw, hfr⟩ := exists_fresh_interval ha hbot
    obtain ⟨j, hj0, hconf⟩ := hsh r u w hru huw hfr univ univ_mem
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    obtain ⟨s, hs, t, ht', w', hw', htw, -, hag, -⟩ := hconf
    have hshared : (Passage.ray ⊤ v (S v f) k θ).shared (Passage.ray ⊤ (q n) (S (q n) f) k θ) :=
      ⟨s, by rw [ha.all]; trivial, t, ht', w, by rw [ha.all]; trivial, w', hw',
        hs.2.trans huw, htw, hag.1⟩
    have htail := (hP n).1 hshared
    refine ⟨n, ?_⟩
    rw [hcq n, hcv]
    exact sameTail_symm htail
  have hkey : ∀ v w, ∀ᵐ f ∂μ, L v f = L w f ↔ (C v f).sameTail (C w f) := by
    intro v w
    filter_upwards [hex v, hex w, hrep v, hrep w, ae_all_iff.2 fun n => hrep (q n)] with
      f hv hw ⟨pv, hpv⟩ ⟨pw, hpw⟩ hpq
    constructor
    · intro h
      obtain ⟨p, hp'⟩ := hpq (L v f)
      have h1 : (C (q (L v f)) f).sameTail (C v f) := Nat.sInf_mem hv
      have h2 : (C (q (L w f)) f).sameTail (C w f) := Nat.sInf_mem hw
      rw [← h] at h2
      exact hpv.trans hp' hpw (sameTail_symm h1) h2
    · intro h
      have hset : {i : ℕ | (C (q i) f).sameTail (C v f)} =
          {i : ℕ | (C (q i) f).sameTail (C w f)} := by
        ext i
        obtain ⟨p, hp'⟩ := hpq i
        exact ⟨fun h1 => hp'.trans hpv hpw h1 h,
          fun h1 => hp'.trans hpw hpv h1 (sameTail_symm h)⟩
      show sInf _ = sInf _
      rw [hset]
  refine ⟨L, hLm, ?_, ?_⟩
  · intro z w hzw r s hrs
    set lam : ℝ := s - r with hlamdef
    have hlam : 0 < lam := by rw [hlamdef]; linarith
    set κ : ℂ := z + (r : ℂ) * (w - z) - (lam : ℂ) * z with hκ
    have e1 : (lam : ℂ) * z + κ = z + (r : ℂ) * (w - z) := by rw [hκ]; ring
    have e2 : (lam : ℂ) * w + κ = z + (s : ℂ) * (w - z) := by
      rw [hκ, hlamdef]
      push_cast
      ring
    rw [← e1, ← e2]
    have hlam0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    set T : Fld ⊤ → Fld ⊤ :=
      affineField (Seed.flow k 0 0).r (lam : ℂ)⁻¹ (-κ) with hTdef
    have hT : MeasurePreserving T μ μ := affine_preserving hr (inv_ne_zero hlam0) (-κ)
    set z₁ : ℂ := (lam : ℂ) * z + κ with hz₁
    set w₁ : ℂ := (lam : ℂ) * w + κ with hw₁
    show b.law {f : Fld ⊤ | L z₁ f ≠ L w₁ f} = b.law {f : Fld ⊤ | L z f ≠ L w f}
    rw [hlawb]
    have hmne : MeasurableSet {f : Fld ⊤ | L z₁ f ≠ L w₁ f} :=
      (measurableSet_eq_fun (hLm z₁) (hLm w₁)).compl
    refine Eq.trans (hT.measure_preimage hmne.nullMeasurableSet).symm ?_
    refine measure_congr ?_
    filter_upwards [hT.quasiMeasurePreserving.ae (hkey z₁ w₁),
      hT.quasiMeasurePreserving.ae (hCe z₁), hT.quasiMeasurePreserving.ae (hCe w₁), hCe z, hCe w,
      hkey z w, seed_cov hk hspec hlam κ z, seed_cov hk hspec hlam κ w] with
      f h1 hA hB hz hw h3 ⟨p, hp1, hp2⟩ ⟨p', hq1, hq2⟩
    change (L z₁ (T f) ≠ L w₁ (T f)) = (L z f ≠ L w f)
    have h4 : (C z₁ (T f)).sameTail (C w₁ (T f)) ↔ (C z f).sameTail (C w f) := by
      rw [hA, hB, hz, hw]
      exact (hp2.sameTail_iff hq2).trans
        ((clks_affine_iff hlam0 κ _).trans (hp1.sameTail_iff hq1).symm)
    exact propext (not_congr (h1.trans (h4.trans h3.symm)))
  · intro Ω _ P h _ hh z w X Y _ hX hY
    have hh' : HasLawOn P h (Gauge.planeLaw (.turns (Seed.flow k 0 0).r) (⊤ : Window)) :=
      ⟨hh.1, hh.2.trans (hlawb.trans (plane_law_eq hr).symm)⟩
    have pull : ∀ {Q : Fld ⊤ → Prop}, (∀ᵐ f ∂μ, Q f) → ∀ᵐ x ∂P, Q (h x) := by
      intro Q hQ
      have hm : P.map h = μ := hh.2.trans hlawb
      exact ae_of_ae_map hh.1 (hm.symm ▸ hQ)
    have huniq : ∀ (v : ℂ) (Z : Ω → Ray), RaySample b (.flow k 0 0) P v θ h Z →
        ∀ᵐ x ∂P, Z x = S v (h x) := by
      intro v Z hZ
      obtain ⟨-, -, hbr⟩ := hZ
      change if (⊤ : Window) = ⊤ then _ else _ at hbr
      rw [if_pos rfl] at hbr
      obtain ⟨e', he', hal⟩ := hbr
      obtain ⟨-, -, hu⟩ := hspec v Ω P h hh'
      exact hu Z ⟨e', he', hal⟩
    filter_upwards [huniq z X hX, huniq w Y hY, pull (hkey z w), pull (hCe z), pull (hCe w)] with
      x h1 h2 h3 h4 h5
    show L z (h x) = L w (h x) ↔ _
    rw [h3, h4, h5, h1, h2]

/-- **Borel tail classes** (IG 12092–12110), from the pair statement. -/
theorem classes_of_pairLaw (k θ : ℝ) (hk : flowing k) {b : Background}
    (hb : b.fits (.flow k 0 0)) (hu : b.U = ⊤) (hpair : PairLaw k θ) :
    ∃ L, Classes k θ b L := by
  obtain ⟨hv, -, hg⟩ := hb
  obtain ⟨U, m, g⟩ := b
  change U = ⊤ at hu
  subst hu
  have hm : m = fun _ => 0 := by
    rcases hv with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact absurd rfl h
    · exact h
  have hg' : g = .turns (Seed.flow k 0 0).r := hg rfl
  subst hm hg'
  exact classes_plane k θ hk hpair

end IGBlueprint.Lib.N28_4
