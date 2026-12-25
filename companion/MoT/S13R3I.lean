import IGBlueprint.Lib.N9_4Conjugate
import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N79_1FedConCrv
import IGBlueprint.Lib.N8_2ArcCloseSet
import MoT.S13R3H
import MoT.S12E1F
import MoT.S13C2B

/-!
# 12.E3, part I: the space of the data; the clauses of a configuration except the banks of the pieces

`Cod` is a standard Borel space, `wd z` the configuration with the code `z`, `cod x` the code of `x`. On the Borel set `GD` of the codes with a simple
chord, the clauses are Borel or universally measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real Classical

namespace MoT.S13R3

open MoT.Anc

abbrev Cod : Type := (HField × Curve) × Shl ℝ × Shl ℂ

def wd (z : Cod) : Weld := ⟨z.1.1, z.1.2, dec z.2.1, dec z.2.2⟩
def cod (d : (HField × Curve) × Measure ℝ × Measure ℂ) : Cod := (d.1, enc d.2.1, enc d.2.2)

theorem std_field : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
theorem std_curve : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
attribute [local instance] std_field std_curve

theorem std_cod : StandardBorelSpace Cod := by
  have := std_shl ℝ
  have := std_shl ℂ
  infer_instance
attribute [local instance] std_cod

/-- The simple chords. -/
def GC : Set Curve := {c | c.Simple ∧ halfChord c}
theorem meas_GC : MeasurableSet GC := Lib.N4_5I.measurableSet_simple.inter IGBlueprint.Lib.N9_4.conj_measurableSet_halfChord

/-- The codes with a simple chord. -/
abbrev GD : Type := {z : Cod // z.1.2 ∈ GC}
theorem meas_GD : MeasurableSet {z : Cod | z.1.2 ∈ GC} := measurable_fst.snd meas_GC
instance std_GC : StandardBorelSpace GC := meas_GC.standardBorel
instance std_GD : StandardBorelSpace GD := meas_GD.standardBorel

theorem meas_h : Measurable fun z : GD => (wd z.1).h := measurable_subtype_coe.fst.fst
theorem meas_c : Measurable fun z : GD => (⟨(wd z.1).c, z.2⟩ : GC) := measurable_subtype_coe.fst.snd.subtype_mk
theorem meas_c' : Measurable fun z : GD => (wd z.1).c := measurable_subtype_coe.fst.snd
theorem meas_ray : Measurable fun z : GD => (wd z.1).ray := measurable_dec.comp measurable_subtype_coe.snd.fst
theorem meas_seam : Measurable fun z : GD => (wd z.1).seam := measurable_dec.comp measurable_subtype_coe.snd.snd
theorem meas_area (γ : ℝ) : Measurable fun z : GD => qArea γ (wd z.1).h := ((S03A2M.choice_borel _).1 hWin).1.comp meas_h

variable {B : Type} [MeasurableSpace B]

theorem ray_sec {S : Set (ℝ × (GD × B))} (hS : MeasurableSet S) : Measurable fun p : GD × B => (wd p.1.1).ray {v | (v, p) ∈ S} :=
  meas_sec isOpen_univ (meas_ray.comp measurable_fst) (fun _ => loc_dec _) hS
theorem seam_sec {S : Set (ℂ × (GD × B))} (hS : MeasurableSet S) : Measurable fun p : GD × B => (wd p.1.1).seam {v | (v, p) ∈ S} :=
  meas_sec isOpen_univ (meas_seam.comp measurable_fst) (fun _ => loc_dec _) hS

/-- The arcs of the simple chords are Borel. -/
theorem meas_arc : MeasurableSet {p : ℂ × (GC × ℝ × ℝ) | 0 ≤ p.2.2.1 ∧ p.2.2.2 ≤ 1 ∧ pt p.1 ∈ p.2.1.1.run '' Ioo p.2.2.1 p.2.2.2} := by
  have hS : MeasurableSet {p : ℝ × (GC × ℝ × ℝ) | (0 ≤ p.2.2.1 ∧ p.2.2.2 ≤ 1) ∧ p.2.2.1 < p.1 ∧ p.1 < p.2.2.2} :=
    ((measurableSet_le measurable_const measurable_snd.snd.fst).inter (measurableSet_le measurable_snd.snd.snd measurable_const)).inter
      ((measurableSet_lt measurable_snd.snd.fst measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd.snd.snd))
  have hr : ∀ (c : Curve) {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → c.run v = c.rep (projIcc 0 1 zero_le_one v) := fun c v hv => by
    rw [projIcc_of_mem _ hv]; exact Lib.N17_2Chart.run_coe c ⟨v, hv⟩
  have hf : Measurable fun p : ℝ × (GC × ℝ × ℝ) => (p.2.1.1.rep (projIcc 0 1 zero_le_one p.1), p.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    have h1 : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
      continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_snd))
    exact h1.measurable.comp ((Lib.CurveRepMeasurable.measurable_rep.comp (measurable_subtype_coe.comp measurable_snd.fst)).prodMk measurable_fst)
  have him := hS.image_of_measurable_injOn hf ?_
  · have hp : Measurable fun p : ℂ × (GC × ℝ × ℝ) => (pt p.1, p.2) := (S12E1.emb_pt.measurable.comp measurable_fst).prodMk measurable_snd
    convert hp him using 1
    ext ⟨w, c, t, u⟩
    constructor
    · rintro ⟨h1, h2, v, hv, e⟩
      exact ⟨(v, c, t, u), ⟨⟨h1, h2⟩, hv⟩, Prod.ext ((hr c.1 ⟨h1.trans hv.1.le, hv.2.le.trans h2⟩).symm.trans e) rfl⟩
    · rintro ⟨⟨v, c', t', u'⟩, ⟨⟨h1, h2⟩, hv⟩, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl, rfl⟩ : c' = c ∧ t' = t ∧ u' = u := by simpa using e2
      exact ⟨h1, h2, v, hv, (hr _ ⟨h1.trans hv.1.le, hv.2.le.trans h2⟩).trans e1⟩
  · rintro ⟨v, a⟩ ⟨⟨h1, h2⟩, h3, h4⟩ ⟨v', a'⟩ ⟨⟨h1', h2'⟩, h3', h4'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : a = a' := e2
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨h1.trans h3.le, h4.le.trans h2⟩
    have hv' : v' ∈ Icc (0 : ℝ) 1 := ⟨h1'.trans h3'.le, h4'.le.trans h2'⟩
    refine Prod.ext (a.1.2.1 hv hv' ?_) rfl
    rw [hr _ hv, hr _ hv']; exact e1

/-- The mass of an arc. -/
theorem meas_seam_arc : ∃ F : GD × ℝ × ℝ → ℝ≥0∞, Measurable F ∧ ∀ z t u, 0 ≤ t → u ≤ 1 → F (z, t, u) = (wd z.1).seam (pt ⁻¹' ((wd z.1).c.run '' Ioo t u)) := by
  have hm : Measurable fun p : ℂ × (GD × ℝ × ℝ) => (p.1, ((⟨(wd p.2.1.1).c, p.2.1.2⟩ : GC), p.2.2)) :=
    measurable_fst.prodMk ((meas_c.comp measurable_snd.fst).prodMk measurable_snd.snd)
  refine ⟨_, seam_sec (hm meas_arc), fun z t u ht hu => ?_⟩
  congr 1
  ext w; exact ⟨fun h => h.2.2, fun h => ⟨ht, hu, h⟩⟩

theorem raySet_mem (s : Side) (B : Set ℝ) (v : ℝ) : v ∈ raySet s B ↔ s.sign * v ∈ B := by
  have h1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  constructor
  · rintro ⟨x, hx, rfl⟩; show s.sign * (s.sign * x) ∈ B; rwa [← mul_assoc, h1, one_mul]
  · intro h; exact ⟨_, h, by show s.sign * (s.sign * v) = v; rw [← mul_assoc, h1, one_mul]⟩

theorem meas_raySet (s : Side) {B : Set ℝ} (hB : MeasurableSet B) : MeasurableSet (raySet s B) := by
  have e : raySet s B = (fun v => s.sign * v) ⁻¹' B := ext fun v => raySet_mem s B v
  rw [e]; exact (measurable_const_mul _) hB

theorem um_all [StandardBorelSpace B] {p : GD → B → Prop} (h : MeasurableSet {q : GD × B | p q.1 q.2}) : UMeasurableSet {z : GD | ∀ b, p z b} :=
  UMeasurableSet.setOf_forall h

variable {γ : ℝ} {R : Measure ℂ → HField}

/-- The clauses except `outer` and `inner`, on codes with a simple chord. -/
structure Mild (γ : ℝ) (R : Measure ℂ → HField) (x : Weld) : Prop where
  area : Rule γ x.h
  recover : ∀ a : ℝ, R (qArea γ (chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) x.h)) = chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) x.h
  null : qArea γ x.h x.c.finiteTrace = 0
  seam_on : x.seam (pt ⁻¹' x.c.openTrace)ᶜ = 0
  seam_atom : ∀ z, x.seam {z} = 0
  seam_pos : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < p.2 → p.2 ≤ 1 → 0 < x.seam (pt ⁻¹' (x.c.run '' Ioo p.1 p.2))
  seam_fin : ∀ u : ℝ, u < 1 → x.seam (pt ⁻¹' (x.c.run '' Ioo 0 u)) < ⊤
  ray_atom : ∀ a, x.ray {a} = 0
  ray_pos : ∀ p : ℝ × ℝ, p.1 < p.2 → 0 < x.ray (Ioo p.1 p.2)
  ray_fin : ∀ s a, x.ray (raySet s (Ioc 0 a)) < ⊤
  total : (x.seam univ = ⊤ ∧ ∀ s, x.ray (raySet s (Ioi 0)) = ⊤) ∨ (x.seam univ < ⊤ ∧ ∀ s, x.ray (raySet s (Ioi 0)) < ⊤)
  contact_ray : x.ray x.c.realTrace = 0
  contact_seam : x.seam {z | z.im = 0} = 0

theorem um_of {S : Set GD} (h : MeasurableSet S) : UMeasurableSet S := UMeasurableSet.of_measurableSet h

theorem um_recover (γ : ℝ) (hR : Measurable R) : UMeasurableSet {z : GD | ∀ a : ℝ, R (qArea γ (chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) (wd z.1).h)) =
    chg γ hWin (mulChart ((Real.exp a : ℝ) : ℂ)) (wd z.1).h} := by
  have h0 : Measurable fun q : HField × ℝ => chg γ hWin (mulChart ((Real.exp q.2 : ℝ) : ℂ)) q.1 :=
    S05M6.measurable_chg_family (Ω := ℝ) γ (U := hWin) (V := hWin) (F := fun a => mulChart ((Real.exp a : ℝ) : ℂ))
      (fun a => conf_mul_half (Real.exp_pos a)) fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z
  have h2 : MeasurableSet {q : HField × ℝ | R (qArea γ (chg γ hWin (mulChart ((Real.exp q.2 : ℝ) : ℂ)) q.1)) =
      chg γ hWin (mulChart ((Real.exp q.2 : ℝ) : ℂ)) q.1} :=
    measurableSet_eq_fun (hR.comp (((S03A2M.choice_borel γ).1 hWin).1.comp h0)) h0
  exact (UMeasurableSet.setOf_forall h2).preimage meas_h

theorem meas_null (γ : ℝ) : MeasurableSet {z : GD | qArea γ (wd z.1).h (wd z.1).c.finiteTrace = 0} := by
  have h1 : MeasurableSet {p : ℂ × GD | p.1 ∈ (wd p.2.1).c.finiteTrace} :=
    (measurable_fst.prodMk (meas_c'.comp measurable_snd)) Lib.N35_4FinCho.measurableSet_finite
  exact (meas_sec hWin.isOpen (meas_area γ) (fun z => S12N.loc_area γ _) h1) (measurableSet_singleton 0)

theorem meas_on : MeasurableSet {z : GD | (wd z.1).seam (pt ⁻¹' (wd z.1).c.openTrace)ᶜ = 0} := by
  have h1 : MeasurableSet {p : ℂ × GD | pt p.1 ∈ (wd p.2.1).c.openTrace} := by
    have hm : Measurable fun p : ℂ × GD => (p.1, ((⟨(wd p.2.1).c, p.2.2⟩ : GC), (0 : ℝ), (1 : ℝ))) :=
      measurable_fst.prodMk ((meas_c.comp measurable_snd).prodMk measurable_const)
    convert hm meas_arc using 1
    ext p; exact ⟨fun h => ⟨le_rfl, le_rfl, h⟩, fun h => h.2.2⟩
  exact (meas_sec isOpen_univ meas_seam (fun _ => loc_dec _) h1.compl) (measurableSet_singleton 0)

theorem um_seam_atom : UMeasurableSet {z : GD | ∀ w : ℂ, (wd z.1).seam {w} = 0} :=
  um_all ((seam_sec (S := {p : ℂ × GD × ℂ | p.1 = p.2.2}) (measurableSet_eq_fun measurable_fst measurable_snd.snd)) (measurableSet_singleton 0))

theorem um_seam_pos : UMeasurableSet {z : GD | ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < p.2 → p.2 ≤ 1 →
    0 < (wd z.1).seam (pt ⁻¹' ((wd z.1).c.run '' Ioo p.1 p.2))} := by
  obtain ⟨F, hF, hFe⟩ := meas_seam_arc
  refine um_all ?_
  have h1 : MeasurableSet {q : GD × ℝ × ℝ | 0 ≤ q.2.1 → q.2.1 < q.2.2 → q.2.2 ≤ 1 → 0 < F q} :=
    (measurableSet_le measurable_const measurable_snd.fst).imp ((measurableSet_lt measurable_snd.fst measurable_snd.snd).imp
      ((measurableSet_le measurable_snd.snd measurable_const).imp (measurableSet_lt measurable_const hF)))
  convert h1 using 1
  ext ⟨z, t, u⟩
  exact forall_congr' fun ht => forall_congr' fun _ => forall_congr' fun hu => by rw [hFe z t u ht hu]

theorem um_seam_fin : UMeasurableSet {z : GD | ∀ u : ℝ, u < 1 → (wd z.1).seam (pt ⁻¹' ((wd z.1).c.run '' Ioo 0 u)) < ⊤} := by
  obtain ⟨F, hF, hFe⟩ := meas_seam_arc
  refine um_all ?_
  have h1 : MeasurableSet {q : GD × ℝ | q.2 < 1 → F (q.1, 0, q.2) < ⊤} :=
    (measurableSet_lt measurable_snd measurable_const).imp
      (measurableSet_lt (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) measurable_const)
  convert h1 using 1
  ext ⟨z, u⟩
  exact forall_congr' fun hu => by rw [hFe z 0 u le_rfl (le_of_lt hu)]

theorem um_ray_atom : UMeasurableSet {z : GD | ∀ a : ℝ, (wd z.1).ray {a} = 0} :=
  um_all ((ray_sec (S := {p : ℝ × GD × ℝ | p.1 = p.2.2}) (measurableSet_eq_fun measurable_fst measurable_snd.snd)) (measurableSet_singleton 0))

theorem um_ray_pos : UMeasurableSet {z : GD | ∀ p : ℝ × ℝ, p.1 < p.2 → 0 < (wd z.1).ray (Ioo p.1 p.2)} := by
  refine um_all ((measurableSet_lt measurable_snd.fst measurable_snd.snd).imp (measurableSet_lt measurable_const ?_))
  exact ray_sec (S := {p : ℝ × GD × ℝ × ℝ | p.2.2.1 < p.1 ∧ p.1 < p.2.2.2})
    ((measurableSet_lt measurable_snd.snd.fst measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd.snd.snd))

theorem um_ray_fin (s : Side) : UMeasurableSet {z : GD | ∀ a : ℝ, (wd z.1).ray (raySet s (Ioc 0 a)) < ⊤} := by
  refine um_all (measurableSet_lt ?_ measurable_const)
  have h1 : Measurable fun p : ℝ × GD × ℝ => s.sign * p.1 := measurable_fst.const_mul _
  convert ray_sec (B := ℝ) (S := {p : ℝ × GD × ℝ | 0 < s.sign * p.1 ∧ s.sign * p.1 ≤ p.2.2})
    ((measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_snd.snd)) using 3
  ext v; exact raySet_mem s _ v

theorem meas_total : MeasurableSet {z : GD | ((wd z.1).seam univ = ⊤ ∧ ∀ s, (wd z.1).ray (raySet s (Ioi 0)) = ⊤) ∨
    ((wd z.1).seam univ < ⊤ ∧ ∀ s, (wd z.1).ray (raySet s (Ioi 0)) < ⊤)} := by
  have hcs : Countable Side := S13C2.countable_side
  have h1 : Measurable fun z : GD => (wd z.1).seam univ := (Measure.measurable_coe MeasurableSet.univ).comp meas_seam
  have h2 : ∀ s, Measurable fun z : GD => (wd z.1).ray (raySet s (Ioi 0)) := fun s =>
    (Measure.measurable_coe (meas_raySet s measurableSet_Ioi)).comp meas_ray
  have h3 : MeasurableSet {z : GD | ∀ s, (wd z.1).ray (raySet s (Ioi 0)) = ⊤} := by
    have e : {z : GD | ∀ s, (wd z.1).ray (raySet s (Ioi 0)) = ⊤} = ⋂ s, {z : GD | (wd z.1).ray (raySet s (Ioi 0)) = ⊤} := by ext z; simp
    rw [e]; exact MeasurableSet.iInter fun s => (h2 s) (measurableSet_singleton ⊤)
  have h4 : MeasurableSet {z : GD | ∀ s, (wd z.1).ray (raySet s (Ioi 0)) < ⊤} := by
    have e : {z : GD | ∀ s, (wd z.1).ray (raySet s (Ioi 0)) < ⊤} = ⋂ s, {z : GD | (wd z.1).ray (raySet s (Ioi 0)) < ⊤} := by ext z; simp
    rw [e]; exact MeasurableSet.iInter fun s => measurableSet_lt (h2 s) measurable_const
  exact ((h1 (measurableSet_singleton ⊤)).inter h3).union ((measurableSet_lt h1 measurable_const).inter h4)

theorem meas_contact : MeasurableSet {z : GD | (wd z.1).ray (wd z.1).c.realTrace = 0} ∧ MeasurableSet {z : GD | (wd z.1).seam {w | w.im = 0} = 0} := by
  constructor
  · have h1 : MeasurableSet {p : ℝ × GD | p.1 ∈ (wd p.2.1).c.realTrace} := (measurable_fst.prodMk (meas_c'.comp measurable_snd)) S12N.meas_real
    exact (meas_sec isOpen_univ meas_ray (fun _ => loc_dec _) h1) (measurableSet_singleton 0)
  · exact ((Measure.measurable_coe (measurableSet_eq_fun Complex.measurable_im measurable_const)).comp meas_seam) (measurableSet_singleton 0)

theorem um_mild (hR : Measurable R) : UMeasurableSet {z : GD | Mild γ R (wd z.1)} := by
  have k1 : UMeasurableSet {z : GD | Rule γ (wd z.1).h} := um_rule.preimage meas_h
  have key := k1.inter ((um_recover γ hR).inter ((um_of (meas_null γ)).inter ((um_of meas_on).inter (um_seam_atom.inter (um_seam_pos.inter (um_seam_fin.inter
    (um_ray_atom.inter (um_ray_pos.inter ((um_ray_fin .left).inter ((um_ray_fin .right).inter ((um_of meas_total).inter ((um_of meas_contact.1).inter
    (um_of meas_contact.2)))))))))))))
  refine (congrArg UMeasurableSet (Set.ext fun z => ⟨fun h => ?_, fun h => ?_⟩)).mpr key
  · exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10 _, h.10 _, h.11, h.12, h.13⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a10', a11, a12, a13⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, fun s => by cases s; exacts [a10, a10'], a11, a12, a13⟩

end MoT.S13R3
