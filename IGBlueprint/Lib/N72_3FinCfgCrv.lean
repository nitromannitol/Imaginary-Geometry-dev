import IGBlueprint.Lib.N72_3FinCfgStr
import IGBlueprint.Lib.N55_1FinHrm
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N64_5FinMov

/-!
# Node 72.3, `CfgStep`: from the logarithmic plane to the cover in turns

`sc`: one turn is `1`. `Qs`: from the packed plane to the sphere of the cover in turns; the ends of the packed plane go to `pole`. `wf f`: a line on its compact clock.
`exists_par`: curves with a simple clock. `cham_strip`: the lens of a cell gives a chamber.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid lineArc_zero Diam pk_mem Par packed_eq range_pk)
open IGBlueprint.Lib.N48_4Fin (Str)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

local notation "I" => unitInterval

/-! ### One turn is one -/

theorem ci_ne : ((fullTurn : ℝ) * Complex.I : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 ft_pos.ne') Complex.I_ne_zero

def sc (z : ℂ) : ℂ := z / (fullTurn * Complex.I)

theorem sc_ax (r : ℝ) : sc (ax r) = r := by
  unfold sc ax deck; rw [div_eq_iff ci_ne]; push_cast; ring
theorem sc_im (z : ℂ) : (sc z).im = -z.re / fullTurn := by
  have h : sc z = ⟨z.im / fullTurn, -z.re / fullTurn⟩ := by
    unfold sc; rw [div_eq_iff ci_ne]
    have := ft_pos.ne'
    apply Complex.ext <;> simp <;> field_simp
  rw [h]
theorem sc_H {z : ℂ} : sc z ∈ H ↔ z ∈ Hl := by
  show 0 < (sc z).im ↔ z.re < 0
  rw [sc_im]
  constructor
  · intro h; by_contra hn; exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) ft_pos.le))
  · intro h; exact div_pos (by linarith) ft_pos
theorem sc_inj : Injective sc := fun z w h => by unfold sc at h; exact (div_left_inj' ci_ne).1 h
theorem sc_back (z : ℂ) : sc (z * (fullTurn * Complex.I)) = z := mul_div_cancel_right₀ _ ci_ne

/-- The scaling of the plane and of the sphere. -/
def sch : ℂ ≃ₜ ℂ where
  toFun := sc
  invFun z := z * (fullTurn * Complex.I)
  left_inv z := div_mul_cancel₀ _ ci_ne
  right_inv := sc_back
  continuous_toFun := by unfold sc; fun_prop
  continuous_invFun := by fun_prop

def Sc : Sph ≃ₜ Sph := sch.onePointCongr

theorem Sc_pt (z : ℂ) : Sc (pt z) = pt (sc z) := rfl
theorem Sc_pole : Sc pole = pole := rfl

/-- The packed plane goes to the cover in turns. -/
def Qs (x : Sph) : Sph := Sc (N55_1Fin.Gl x)

theorem Qs_cont : Continuous Qs := Sc.continuous.comp N55_1Fin.Gl_cont
theorem Qs_pk (z : ℂ) : Qs (pt (pk z)) = pt (sc z) := by
  unfold Qs; rw [← packed_eq, N55_1Fin.Gl_packed, Sc_pt]
theorem Qs_off {w : ℂ} (h : w ∉ Diam) : Qs (pt w) = pole := by
  unfold Qs N55_1Fin.Gl
  rw [ite_eq_right, Sc_pole]
  rintro ⟨z, hz⟩
  exact h (OnePoint.coe_injective hz ▸ pk_mem z)

/-- `Qs` separates the points of the packed plane with its left end. -/
theorem Qs_inj {v w : ℂ} (hv : v ∈ Diam ∪ {-1}) (hw : w ∈ Diam ∪ {-1}) (h : Qs (pt v) = Qs (pt w)) : v = w := by
  have h0 : (-1 : ℂ) ∉ Diam := N29_5Fin.neg_one_notMem_Diam
  rcases hv with hv | rfl <;> rcases hw with hw | rfl
  · rw [← range_pk] at hv hw
    obtain ⟨z, rfl⟩ := hv; obtain ⟨z', rfl⟩ := hw
    rw [Qs_pk, Qs_pk] at h
    rw [sc_inj (OnePoint.coe_injective h)]
  · rw [← range_pk] at hv; obtain ⟨z, rfl⟩ := hv
    rw [Qs_pk, Qs_off h0] at h; exact absurd h (OnePoint.coe_ne_infty _)
  · rw [← range_pk] at hw; obtain ⟨z, rfl⟩ := hw
    rw [Qs_pk, Qs_off h0] at h; exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rfl

/-! ### Lines on the compact clock -/

def wf (f : ℝ → ℂ) (t : ℝ) : Sph := Qs (pt (lineArc f t))

theorem wf_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (wf f) (Icc 0 1) :=
  (Qs_cont.comp OnePoint.continuous_coe).comp_continuousOn (N29_5Fin.lineArc_continuousOn hf)
theorem wf_zero (f : ℝ → ℂ) : wf f 0 = pole := by unfold wf; rw [lineArc_zero]; exact Qs_off N29_5Fin.neg_one_notMem_Diam
theorem wf_mid (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : wf f t = pt (sc (f (N29_5Fin.lt t))) := by unfold wf; rw [lineArc_mid ht, Qs_pk]
theorem arc_dm (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : lineArc f t ∈ Diam ∪ {-1} := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, lineArc_zero]; exact Or.inr rfl
  · exact Or.inl (N29_5Fin.lineArc_mem ⟨h, ht.2⟩)
theorem wf_iff {f g : ℝ → ℂ} {t u : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hu : u ∈ Ico (0:ℝ) 1) : wf f t = wf g u ↔ lineArc f t = lineArc g u :=
  ⟨fun h => Qs_inj (arc_dm f ht) (arc_dm g hu) h, fun h => congrArg (fun x => Qs (pt x)) h⟩
theorem wf_inj {f : ℝ → ℂ} (hf : ProperLine f) : InjOn (wf f) (Ico 0 1) := fun t ht u hu h =>
  N29_5Fin.lineArc_injOn hf (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hu) ((wf_iff ht hu).1 h)

/-! ### Curves with a simple clock -/

/-- A curve on the clock of a function without double points. -/
theorem exists_par {F : ℝ → Sph} (hc : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1)) : ∃ φ, Par (Curve.ofFun F) F φ := by
  obtain ⟨φ, h⟩ := exists_clocked hc
  refine ⟨φ, h.simple hi, fun t ht => h.maps ht, h.run, h.strict fun x y h1 h2 h3 => ⟨y, ⟨h2.le, le_rfl⟩, fun e => ?_⟩, fun u hu => h.surj hu⟩
  exact h2.ne' (hi ⟨h1.trans h2.le, h3⟩ ⟨h1, h2.le.trans h3⟩ e)

theorem par_prec {X : Curve} {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X F φ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : X.precedes (F s) (F t) ↔ s ≤ t := by
  rw [← h.run s hs, ← h.run t ht, N47_2Fin.prec_iff h.simple (h.mem s hs) (h.mem t ht), h.mono.le_iff_le hs ht]

theorem par_trace {X : Curve} {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X F φ) : X.trace = F '' I := by
  have := h.image (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [h.zero, h.one] at this

theorem par_Ioo {X : Curve} {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X F φ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : X.run '' Ioo (φ s) (φ t) = F '' Ioo s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.surj u ⟨(h.mem s hs).1.trans hu.1.le, hu.2.le.trans (h.mem t ht).2⟩
    exact ⟨q, ⟨(h.mono.lt_iff_lt hs hq).1 hu.1, (h.mono.lt_iff_lt hq ht).1 hu.2⟩, (h.run q hq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqI : q ∈ I := ⟨hs.1.trans hq.1.le, hq.2.le.trans ht.2⟩
    exact ⟨φ q, ⟨(h.mono.lt_iff_lt hs hqI).2 hq.1, (h.mono.lt_iff_lt hqI ht).2 hq.2⟩, h.run q hqI⟩

/-- The first piece of a line, up to the time `σ`. -/
def wp (f : ℝ → ℂ) (σ : ℝ) : Curve := Curve.ofFun fun t => wf f (σ * t)

theorem piece_mem {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ I) : σ * t ∈ Icc 0 σ := ⟨mul_nonneg hσ.1.le ht.1, mul_le_of_le_one_right hσ.1.le ht.2⟩

theorem wp_par {f : ℝ → ℂ} (hf : ProperLine f) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : ∃ φ, Par (wp f σ) (fun t => wf f (σ * t)) φ := by
  have hI : ∀ t ∈ Icc (0:ℝ) 1, σ * t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨(piece_mem hσ ht).1, (piece_mem hσ ht).2.trans_lt hσ.2⟩
  refine exists_par ((wf_cont hf).comp (by fun_prop) fun t ht => Ico_subset_Icc_self (hI t ht)) fun t ht u hu e => ?_
  exact mul_left_cancel₀ hσ.1.ne' (wf_inj hf (hI t ht) (hI u hu) e)

theorem piece_image (F : ℝ → Sph) {σ : ℝ} (hσ : 0 < σ) : (fun t => F (σ * t)) '' Icc 0 1 = F '' Icc 0 σ := by
  rw [show (fun t => F (σ * t)) = F ∘ fun t => σ * t from rfl, image_comp]
  congr 1
  rw [image_mul_left_Icc' hσ]; simp

theorem wp_trace {f : ℝ → ℂ} (hf : ProperLine f) {σ : ℝ} (hσ : σ ∈ Ioo (0:ℝ) 1) : (wp f σ).trace = wf f '' Icc 0 σ := by
  obtain ⟨φ, h⟩ := wp_par hf hσ
  rw [par_trace h]; exact piece_image _ hσ.1

/-! ### The chamber of a cell -/

/-- The chamber of a cell of two lines. -/
def ch (f g : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) : Chamber := ⟨pt '' (sc '' (pk ⁻¹' jordanIn (loop f g s₀ s₁ t₀ t₁))), wf f s₁, wf f s₀⟩

/-- A chart into the plane, scaled. -/
theorem ext_sc {F : SphereMap} {D : Set ℂ} (h : Extended F half (pt '' D)) : Extended (Sc ∘ F) half (pt '' (sc '' D)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hi : pt '' (sc '' D) = Sc '' (pt '' D) := by rw [image_image, image_image]; rfl
  rw [hi]
  refine ⟨⟨h1, ⟨Sc.isOpenMap _ h2.1, h2.2.image _ Sc.continuous.continuousOn⟩, ?_, Sc.continuous.comp_continuousOn h4, fun z hz hn => ?_⟩, Sc.continuous.comp_continuousOn h6⟩
  · exact (Sc.injective.injOn.bijOn_image).comp h3
  · have hF : ∀ w, pt w ∈ half → ∃ v, F (pt w) = pt v := fun w hw => by
      obtain ⟨v, -, e⟩ := h3.mapsTo hw; exact ⟨v, e.symm⟩
    have h7 := h5 z hz (by obtain ⟨v, e⟩ := hF z hz; rw [e]; exact OnePoint.coe_ne_infty _)
    have h8 : DifferentiableAt ℂ (fun w => sc (localCoord F w)) z := by unfold sc; exact h7.div_const _
    refine h8.congr_of_eventuallyEq ?_
    filter_upwards [(h1.1.preimage OnePoint.continuous_coe).mem_nhds hz] with w hw
    obtain ⟨v, e⟩ := hF w hw
    show value (Sc (F (pt w))) = sc (value (F (pt w)))
    rw [e]; rfl

variable {f g : ℝ → ℂ} {s₀ s₁ t₀ t₁ : ℝ}

/-- **The chart of the chamber of a cell which ends before the right end.** -/
theorem ch_strip (S : Str (Pa f) (Pa g)) (h : Cell f g s₀ s₁ t₀ t₁) (hs : s₁ < 1) : ∃ F, StripChart F (ch f g s₀ s₁ t₀ t₁).U (ch f g s₀ s₁ t₀ t₁).leave (ch f g s₀ s₁ t₀ t₁).enter ∧
    bank F .right = wf f '' Ioo s₀ s₁ ∧ bank F .left = wf g '' Ioo t₀ t₁ := by
  obtain ⟨l, hl, hD⟩ := S.lens_of_cell (a := Pa f) (c := Pa g) h
  obtain ⟨u₀, u₁, v₀, v₁, C⟩ := S.cof hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := S.cof_uniq C h hD
  have hroom : l.room = pt '' jordanIn (loop f g u₀ u₁ v₀ v₁) := C.room
  have hv := hl.1
  have hE := ext_sc (N55_1Fin.ext_lens hv)
  have ht1 : v₁ < 1 := by
    refine lt_of_le_of_ne h.t1 fun e1 => ?_
    have h1 := h.closing
    rw [e1, N29_5Fin.lineArc_one, ← N29_5Fin.lineArc_one (f := f)] at h1
    exact hs.ne (N29_5Fin.lineArc_injOn S.la h.s1I ⟨zero_le_one, le_rfl⟩ h1)
  have hcl : closure l.room ⊆ pt '' (Diam ∪ {-1}) := by
    rw [hroom, N29_5Fin.closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan S.la S.lc)), InteractingSLE.WangWu.closure_jordanIn (h.jordan S.la S.lc)]
    refine image_mono (union_subset (h.inside_Diam.trans subset_union_left) (union_subset ?_ ?_))
    · rintro _ ⟨t, ht, rfl⟩; exact arc_dm f ⟨h.s0.trans ht.1, ht.2.trans_lt hs⟩
    · rintro _ ⟨t, ht, rfl⟩; exact arc_dm g ⟨h.t0.trans ht.1, ht.2.trans_lt ht1⟩
  refine ⟨Qs ∘ l.chart, ⟨⟨?_, ?_, ?_⟩, fun x hx y hy e1 => ?_⟩, ?_, ?_⟩
  · rw [hD] at hE; exact hE
  · show Qs (l.chart (pt 0)) = _
    rw [show l.chart (pt 0) = l.entry from rfl, C.en]; rfl
  · show Qs (l.chart pole) = _
    rw [show l.chart pole = l.exit from rfl, C.ex]; rfl
  · obtain ⟨v, hv1, e2⟩ := hcl (hv.2.2.2.1.mapsTo hx)
    obtain ⟨w, hw1, e3⟩ := hcl (hv.2.2.2.1.mapsTo hy)
    refine hv.2.2.2.1.injOn hx hy ?_
    have e4 : Qs (l.chart x) = Qs (l.chart y) := e1
    rw [← e2, ← e3] at e4 ⊢
    rw [Qs_inj hv1 hw1 e4]
  · have h1 := hl.2.2.2.2.1
    rw [C.en, C.ex, (N29_5Fin.between_eq (a := Pa f) S.la h.s0I h.s1I h.slt).2] at h1
    show (Qs ∘ l.chart) '' _ = _
    rw [image_comp, show l.chart '' Side.right.physicalRay = bank l.chart .right from rfl, ← h1, image_image, image_image]; rfl
  · have h1 := hl.2.2.2.2.2
    have o1 : lineArc (Pa f).pos u₀ = lineArc (Pa g).pos v₀ := h.opening
    have o2 : lineArc (Pa f).pos u₁ = lineArc (Pa g).pos v₁ := h.closing
    rw [C.en, C.ex, o1, o2, (N29_5Fin.between_eq (a := Pa g) S.lc h.t0I h.t1I h.tlt).2] at h1
    show (Qs ∘ l.chart) '' _ = _
    rw [image_comp, show l.chart '' Side.left.physicalRay = bank l.chart .left from rfl, ← h1, image_image, image_image]; rfl

end IGBlueprint.Lib.N72_3Fin.Cfg
