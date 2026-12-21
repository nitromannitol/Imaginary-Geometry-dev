import IGBlueprint.Lib.N3_2ZhanVectorStable
import InteractingSLE.Spec.Supplement.GW2BjRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.Theorem14.GW2Bh

/-- A scalar additive noise drives the first coordinate of the two-gap
system. The existing Bernstein readout works for each of its coordinates
by the vector stability estimate. -/
theorem vectorLipSol_coord_unifLip {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) {T : ℝ≥0} {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (x : ℝ×ℝ) (a : ℝ) :
    UnifLip T (fun w=>(vectorLipSol hf hM T x (fun t=>(a*w t,0)) s).1) (|a| * (1+Real.exp (K*s))) ∧
    UnifLip T (fun w=>(vectorLipSol hf hM T x (fun t=>(a*w t,0)) s).2) (|a| * (1+Real.exp (K*s))) := by
  have hbound (w w' : ℝ→ℝ) (hw : Continuous w) (hw' : Continuous w') (δ : ℝ) (hδ : 0≤δ)
      (hd : ∀ t∈Icc (0:ℝ) T,|w t-w' t|≤δ) :
      ‖vectorLipSol hf hM T x (fun t=>(a*w t,0)) s-vectorLipSol hf hM T x (fun t=>(a*w' t,0)) s‖≤
        (|a| * (1+Real.exp (K*s)))*δ := by
    have h := norm_vectorLipSol_sub_le hf hM (w:=fun t=>(a*w t,0)) (w':=fun t=>(a*w' t,0))
      ((continuous_const.mul hw).prodMk continuous_const) ((continuous_const.mul hw').prodMk continuous_const)
      (mul_nonneg (abs_nonneg a) hδ) (fun t ht=>by
        rw [Prod.norm_def]
        change max |a*w t-a*w' t| |(0:ℝ)-0|≤ |a| * δ
        rw [show a*w t-a*w' t=a*(w t-w' t) by ring,abs_mul,sub_self,abs_zero,max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hd t ht) (abs_nonneg a)) x s hs
    exact h.trans_eq (by ring)
  constructor
  · intro w w' hw hw' δ hδ hd
    exact (norm_fst_le _).trans (hbound w w' hw hw' δ hδ hd)
  · intro w w' hw hw' δ hδ hd
    exact (norm_snd_le _).trans (hbound w w' hw hw' δ hδ hd)

/-- A Borel two-vector readout of the finite solution from a scalar path
observed on `[0,T]`. -/
def vectorLipRead {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) (T : ℝ≥0) (x : ℝ×ℝ) (a s : ℝ)
    (w : ℝ≥0→ℝ) : ℝ×ℝ :=
  (lipRead T (fun v=>(vectorLipSol hf hM T x (fun t=>(a*v t,0)) s).1) w,
   lipRead T (fun v=>(vectorLipSol hf hM T x (fun t=>(a*v t,0)) s).2) w)

theorem measurable_vectorLipRead {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) {T : ℝ≥0} {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (x : ℝ×ℝ) (a : ℝ) : Measurable (vectorLipRead hf hM T x a s) := by
  obtain ⟨h1,h2⟩ := vectorLipSol_coord_unifLip hf hM hs x a
  exact (measurable_lipRead (by positivity) h1).prodMk (measurable_lipRead (by positivity) h2)

theorem vectorLipRead_eq {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) {T : ℝ≥0} (hT : 0<T) {s : ℝ} (hs : s∈Icc (0:ℝ) T)
    (x : ℝ×ℝ) (a : ℝ) {w : ℝ≥0→ℝ} (hw : ContinuousOn w (Iic T)) :
    vectorLipRead hf hM T x a s w=vectorLipSol hf hM T x (fun t=>(a*frozenDrive w T t,0)) s := by
  obtain ⟨h1,h2⟩ := vectorLipSol_coord_unifLip hf hM hs x a
  exact Prod.ext (lipRead_eq hT (by positivity) h1 hw) (lipRead_eq hT (by positivity) h2 hw)

/-- The adapted clipped evolution with scalar additive driving noise. -/
def vectorLipProcess {Ω : Type} {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) (x : ℝ×ℝ) (a : ℝ)
    (B : ℝ≥0→Ω→ℝ) (t : ℝ≥0) (ω : Ω) : ℝ×ℝ :=
  if t=0 then x else vectorLipRead hf hM t x a t (fun s=>B (min s t) ω)

theorem measurable_vectorLipProcess {Ω : Type} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ} (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M)
    (x : ℝ×ℝ) (a : ℝ) {B : ℝ≥0→Ω→ℝ} (hB : ∀ t,Measurable[𝓕 t] (B t)) (t : ℝ≥0) :
    Measurable[𝓕 t] (vectorLipProcess hf hM x a B t) := by
  by_cases ht : t=0
  · have he : vectorLipProcess hf hM x a B t=(fun _ : Ω=>x) := by funext ω; simp [vectorLipProcess,ht]
    rw [he]
    exact measurable_const
  · have he : vectorLipProcess hf hM x a B t=(fun ω=>vectorLipRead hf hM t x a t (fun s=>B (min s t) ω)) := by funext ω; simp [vectorLipProcess,ht]
    rw [he]
    have hBm : Measurable[𝓕 t] (fun ω s=>B (min s t) ω) := by
      letI : MeasurableSpace Ω := 𝓕 t
      exact Measurable.of_eval fun s=>(hB (min s t)).mono (𝓕.mono (min_le_right s t)) le_rfl
    exact (measurable_vectorLipRead hf hM ⟨t.2,le_rfl⟩ x a).comp hBm

/-- The process restricted to a finite horizon is the unique shifted
vector solution on that horizon, for every continuous input path. -/
theorem vectorLipProcess_eq {Ω : Type} {f : (ℝ×ℝ)→ℝ×ℝ} {K : ℝ≥0} {M : ℝ}
    (hf : LipschitzWith K f) (hM : ∀ y,‖f y‖≤M) (x : ℝ×ℝ) (a : ℝ)
    {B : ℝ≥0→Ω→ℝ} {ω : Ω} (hB : Continuous (B · ω)) (hB0 : B 0 ω=0)
    {t T : ℝ≥0} (htT : t≤T) : vectorLipProcess hf hM x a B t ω=
      vectorLipSol hf hM T x (fun u=>(a*B u.toNNReal ω,0)) t := by
  let w' : ℝ→ℝ×ℝ := fun u=>(a*B u.toNNReal ω,0)
  have hw' : Continuous w' := (continuous_const.mul (hB.comp continuous_real_toNNReal)).prodMk continuous_const
  by_cases ht : t=0
  · have h0 := (vectorLipUnc_spec hf hM T x hw').1
    rw [show vectorLipProcess hf hM x a B t ω=x by simp [vectorLipProcess,ht],ht]
    change x=vectorLipSol hf hM T x w' 0
    rw [vectorLipSol,h0,show w' 0=(0,0) by simp [w',hB0]]
    exact (add_zero x).symm
  · let b : ℝ≥0→ℝ := fun s=>B (min s t) ω
    have hb : Continuous b := hB.comp (continuous_id.min continuous_const)
    have hw : Continuous (fun u : ℝ=>(a*frozenDrive b t u,(0:ℝ))) := by
      have h := continuous_frozenDrive (w:=b) (t₂:=(t:ℝ)) (by simpa using hb.continuousOn)
      exact (continuous_const.mul h).prodMk continuous_const
    have he : EqOn (fun u : ℝ=>(a*frozenDrive b t u,0)) w' (Icc (0:ℝ) t) := by
      intro u hu
      simp [frozenDrive_eq hu,b,w',min_eq_left (show u.toNNReal≤t from Real.toNNReal_le_iff_le_coe.2 hu.2)]
    simp only [vectorLipProcess,ht,if_false]
    change vectorLipRead hf hM t x a t b=vectorLipSol hf hM T x w' t
    exact (vectorLipRead_eq hf hM (T:=t) (s:=(t:ℝ)) (pos_of_ne_zero ht) ⟨t.2,le_rfl⟩ x a (w:=b) hb.continuousOn).trans
      (vectorLipSol_congr hf hM htT x hw hw' he ⟨t.2,le_rfl⟩)

end IGBlueprint.Lib.N3_2
