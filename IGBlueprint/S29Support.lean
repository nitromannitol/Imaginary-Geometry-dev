import IGBlueprint.Lib.N29_3L
import IGBlueprint.Fields

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Preterminal time is [0,∞) in any original continuous clock,
before dividing out intervals of constant capacity. -/

structure HalfPath where
  η : ℝ≥0 → ℂ
deriving Inhabited

namespace HalfPath

instance : MeasurableSpace HalfPath := observed fun a : HalfPath =>
  (a.η, decide (Continuous a.η))

def valid (a : HalfPath) :=
  Continuous a.η ∧ a.η 0 = 0 ∧ (∀ t, 0 ≤ (a.η t).im) ∧
  Tendsto (pt ∘ a.η) atTop (𝓝 pole) ∧ Dense (a.η ⁻¹' H)

def track (a : HalfPath) (t : ℝ≥0) := a.η '' Icc 0 t

def exterior (a : HalfPath) (t : ℝ≥0) : Set ℂ :=
  H \ Classical.epsilon (fun K => InteractingSLE.IsFilling K (a.track t))

def hydro (a : HalfPath) (t c : ℝ≥0) (f : SphereMap) :=
  Extended f half (pt '' a.exterior t) ∧ f pole = pole ∧
  Tendsto (fun z => z * (z - localCoord f z)) (cocompact ℂ ⊓ 𝓟 H) (𝓝 (2*(c : ℂ)))

/-- Half of the half-plane capacity. f is the inverse of g. -/
def data (a : HalfPath) (t : ℝ≥0) :=
  Classical.epsilon fun p : ℝ≥0 × SphereMap => a.hydro t p.1 p.2

def cap (a : HalfPath) (t : ℝ≥0) := (a.data t).1
def f (a : HalfPath) (t : ℝ≥0) := (a.data t).2
def g (a : HalfPath) (t : ℝ≥0) := localCoord (InverseOn (a.f t) half)

def argDeriv (a : HalfPath) (t : ℝ≥0) :=
  Classical.epsilon fun h => Lift (a.exterior t) (a.g t) h ∧
    Tendsto h (cocompact ℂ ⊓ 𝓟 (a.exterior t)) (𝓝 0)

/-- Outermost swallowed point in units of distance on side s. -/
def extent (a : HalfPath) (s : Side) (t : ℝ≥0) :=
  sSup {r : ℝ | 0 ≤ r ∧ ((s.sign*r : ℝ) : ℂ) ∈ a.track t}

def survivingImage (a : HalfPath) (t : ℝ≥0) (x : ℝ) :=
  (limUnder (𝓝[a.exterior t] (x : ℂ)) (a.g t)).re

def edge (a : HalfPath) (s : Side) (t : ℝ≥0) :=
  limUnder (𝓝[>] (a.extent s t)) (fun r => a.survivingImage t (s.sign*r))

/-- The mark x is signed. At zero its side still matters. -/
def mark (a : HalfPath) (s : Side) (x : ℝ) (t : ℝ≥0) :=
  if |x| ≤ a.extent s t then a.edge s t else a.survivingImage t x

def capContinuous (a : HalfPath) (b : ℝ≥0 → ℝ) :=
  ∃ c : ℝ≥0 → ℝ, ContinuousOn c (range a.cap) ∧ b = c ∘ a.cap

def driven (a : HalfPath) (W : ℝ≥0 → ℝ) :=
  W 0 = 0 ∧ a.capContinuous W ∧
  ∃ w : ℝ≥0 → ℝ, W = w ∘ a.cap ∧
    ∀ t, a.exterior t = H \ QuantumZipper.fwdHull (fun t : ℝ => w t.toNNReal) (a.cap t)

def active (a : HalfPath) (t : ℝ≥0) :=
  ¬ ∃ u v, u < t ∧ t < v ∧ a.cap u = a.cap v

def collapse (a : HalfPath) (b : Stage) :=
  b.life = ⊤ ∧ Tendsto a.cap atTop atTop ∧
  (∀ t, a.exterior t = H \ b.toDrive.hull (a.cap t)) ∧
  ∀ t, a.active t → a.η t = b.η (a.cap t)

end HalfPath

/-- 29.3. Mark monotonicity uses outward coordinates on either side. -/
theorem n29_3 (a : HalfPath) (ha : a.valid) :
    (∀ t, a.hydro t (a.cap t) (a.f t)) ∧ a.cap 0 = 0 ∧
    Continuous a.cap ∧ Monotone a.cap ∧
    (∀ t u, a.cap t = a.cap u → a.exterior t = a.exterior u) ∧
    (∀ s, a.edge s 0 = 0 ∧ a.capContinuous (a.edge s) ∧
      Monotone (fun t => s.sign*a.edge s t) ∧
      ∀ x, 0 ≤ s.sign*x → a.mark s x 0 = x ∧ a.capContinuous (a.mark s x) ∧
        Monotone (fun t => s.sign*a.mark s x t)) ∧
    (∀ t, 0 < a.cap t → a.edge .left t < a.edge .right t) ∧
    (Function.Injective a.η → StrictMono a.cap ∧ ∃ W, a.driven W) := by
  have tmpHydro : ∀ t, a.hydro t (a.cap t) (a.f t) := by
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    intro t
    have hex : ∃ p : NNReal × SphereMap, a.hydro t p.1 p.2 := by
      obtain ⟨hK, f, hf⟩ := IGBlueprint.Lib.HydroTrack.exists_isHydro_track hc t
        (fun s => him s) (by rw [h0]; rfl)
      exact ⟨(_, f), hf⟩
    exact Classical.epsilon_spec hex
  have tmpZero (s : Side) :
      a.edge s 0 = 0 ∧ ∀ x, 0 ≤ s.sign*x → a.mark s x 0 = x := by
    have hy := tmpHydro 0
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    have hσ : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    have hext0 : a.exterior 0 = H := by
      unfold HalfPath.exterior HalfPath.track H
      rw [Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc 0),
        Lib.N29_3.fillH_zero h0, sdiff_empty]
    have hy' : Lib.Hydro.IsHydro QuantumZipper.H (a.cap 0) (a.f 0) := by
      unfold HalfPath.hydro at hy; rw [hext0] at hy; exact hy
    have hg : ∀ z ∈ QuantumZipper.H, a.g 0 z = z := fun z hz =>
      Lib.N29_3E.localCoord_inverseOn_eq hy' hz
    have hsurv : ∀ x, a.survivingImage 0 x = x := fun x => by
      unfold HalfPath.survivingImage; rw [hext0]; exact Lib.N29_3E.re_limUnder_eq hg x
    have hextent : a.extent s 0 = 0 := Lib.N29_3E.sSup_zero h0 hσ
    have hedge : a.edge s 0 = 0 := by
      unfold HalfPath.edge; rw [hextent]; simp only [hsurv]; exact Lib.N29_3E.limUnder_mul_zero _
    refine ⟨hedge, fun x _ => ?_⟩
    unfold HalfPath.mark
    split_ifs with h
    · rw [hextent] at h
      rw [hedge, abs_nonpos_iff.1 h]
    · exact hsurv x
  have tmpFlat (s : Side) {t u : ℝ≥0} (h : a.cap t = a.cap u) :
      a.edge s t = a.edge s u ∧ ∀ x, a.mark s x t = a.mark s x u := by
    have hydro_t := tmpHydro
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    have hκ : ∀ t (hK : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t))),
        2 * (a.cap t : ℝ) = Lib.Hydro.hcapOf _ hK :=
      fun t hK => Lib.N29_3.two_mul_eq_hcap hc (hydro_t t) hK
    have hfill := Lib.N29_3.fillH_eq_of_kappa_eq hc h0 hκ h
    have hext : a.exterior t = a.exterior u := by
      unfold HalfPath.exterior HalfPath.track H
      rw [Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc t),
        Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc u), hfill]
    have hdata : a.data t = a.data u := by
      unfold HalfPath.data HalfPath.hydro
      rw [hext]
    have hsurv : a.survivingImage t = a.survivingImage u := by
      funext x
      unfold HalfPath.survivingImage HalfPath.g HalfPath.f
      rw [hext, hdata]
    have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
    have hextent : a.extent s t = a.extent s u := by
      rcases le_total t u with htu | hut
      · exact Lib.N29_3E.sSup_eq_of_fillH_eq hc hd h0 htu hfill hσ
      · exact (Lib.N29_3E.sSup_eq_of_fillH_eq hc hd h0 hut hfill.symm hσ).symm
    have hedge : a.edge s t = a.edge s u := by
      unfold HalfPath.edge; rw [hextent, hsurv]
    refine ⟨hedge, fun x => ?_⟩
    unfold HalfPath.mark
    rw [hextent, hedge, hsurv]
  have tmpCapEdge (s : Side)
      (hcont : ∀ t, Tendsto (a.edge s) (comap a.cap (𝓝 (a.cap t))) (𝓝 (a.edge s t))) :
      a.capContinuous (a.edge s) :=
    Lib.N29_3E.exists_continuousOn_comp (fun _ _ h => (tmpFlat s h).1) hcont
  have tmpCapMark (s : Side) (x : ℝ)
      (hcont : ∀ t, Tendsto (a.mark s x) (comap a.cap (𝓝 (a.cap t))) (𝓝 (a.mark s x t))) :
      a.capContinuous (a.mark s x) :=
    Lib.N29_3E.exists_continuousOn_comp (fun _ _ h => (tmpFlat s h).2 x) hcont
  have tmpM (s : Side) :
      Monotone (fun t => s.sign*a.edge s t) ∧
        ∀ x, 0 ≤ s.sign*x → Monotone (fun t => s.sign*a.mark s x t) := by
    have hydro_t := tmpHydro
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
    set σ := s.sign with hσdef
    have hK : ∀ t, InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t)) :=
      fun t => Lib.N29_3.isHPHull hc h0 t
    choose gK hgK using fun t => (hK t).exists_isMapOut
    have hext : ∀ t, a.exterior t = QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t) := by
      intro t
      unfold HalfPath.exterior HalfPath.track
      exact Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc t)
    have hgeq : ∀ t, EqOn (a.g t) (gK t) (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t)) := by
      intro t z hz
      have hy : Lib.Hydro.IsHydro (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t))
          (a.cap t) (a.f t) := by
        have := hydro_t t; unfold HalfPath.hydro at this; rw [hext t] at this; exact this
      exact Lib.N29_3M.localCoord_inverseOn_eq_of_isMapOut (hK t) hy (hgK t) hz
    have hfree := fun t => Lib.N29_3M.free_of_extent hc h0 hσ t
    have hextent : ∀ t, a.extent s t = sSup (Lib.N29_3M.S a.η σ t) := fun t => rfl
    have hsurv : ∀ t (y : ℝ), a.extent s t < σ * y →
        a.survivingImage t y = (Lib.N29_3R.bv (gK t) y).re := by
      intro t y hy
      obtain ⟨ρ, hρ, hdisj⟩ := hfree t y (by rw [← hextent]; exact hy)
      unfold HalfPath.survivingImage
      rw [hext t, Lib.N29_3M.limUnder_exterior_eq (hK t) (hgK t) (hgeq t) hρ hdisj]
    have hedge : ∀ t, a.edge s t =
        limUnder (𝓝[>] (a.extent s t)) (fun r => (Lib.N29_3R.bv (gK t) (σ * r)).re) := by
      intro t
      unfold HalfPath.edge limUnder
      congr 1
      refine Filter.map_congr ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hsurv t _ (by rw [Lib.N29_3M.sign_mul_sign_mul hσ]; exact hr)
    have hsub : ∀ {t u : ℝ≥0}, t ≤ u → InteractingSLE.fillH (a.η '' Icc 0 t) ⊆
        InteractingSLE.fillH (a.η '' Icc 0 u) := fun htu =>
      InteractingSLE.fillH_mono (image_mono (Icc_subset_Icc le_rfl htu))
    refine ⟨fun t u htu => ?_, fun x hx t u htu => ?_⟩
    · show σ * a.edge s t ≤ σ * a.edge s u
      rw [hedge t, hedge u]
      exact Lib.N29_3M.edge_mono (hK t) (hK u) (hsub htu) (hgK t) (hgK u) hσ
        (Lib.N29_3M.extent_mono hc h0 hσ htu) (hfree t) (hfree u)
    · show σ * a.mark s x t ≤ σ * a.mark s x u
      have habs : |x| = σ * x := by
        rcases hσ with h | h
        · rw [h, one_mul] at hx ⊢; exact abs_of_nonneg hx
        · rw [h] at hx ⊢; rw [abs_of_nonpos (by linarith)]; ring
      have hm : ∀ v, (σ * x ≤ a.extent s v → a.mark s x v = limUnder (𝓝[>] (a.extent s v))
            (fun r => (Lib.N29_3R.bv (gK v) (σ * r)).re)) ∧
          (a.extent s v < σ * x → a.mark s x v = (Lib.N29_3R.bv (gK v) x).re) := by
        intro v
        refine ⟨fun h => ?_, fun h => ?_⟩
        · unfold HalfPath.mark; rw [if_pos (by rw [habs]; exact h), hedge v]
        · unfold HalfPath.mark; rw [if_neg (by rw [habs]; exact not_le.2 h), hsurv v x h]
      exact Lib.N29_3M.mark_mono (hK t) (hK u) (hsub htu) (hgK t) (hgK u) hσ
        (Lib.N29_3M.extent_mono hc h0 hσ htu) (hfree t) (hfree u) x (hm t) (hm u)
  have tmpLR : ∀ t, 0 < a.cap t → a.edge .left t < a.edge .right t := by
    have hydro_t := tmpHydro
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    have hK : ∀ t, InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t)) :=
      fun t => Lib.N29_3.isHPHull hc h0 t
    choose gK hgK using fun t => (hK t).exists_isMapOut
    have hext : ∀ t, a.exterior t = QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t) := by
      intro t
      unfold HalfPath.exterior HalfPath.track
      exact Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc t)
    have hgeq : ∀ t, EqOn (a.g t) (gK t) (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t)) := by
      intro t z hz
      have hy : Lib.Hydro.IsHydro (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t))
          (a.cap t) (a.f t) := by
        have := hydro_t t; unfold HalfPath.hydro at this; rw [hext t] at this; exact this
      exact Lib.N29_3M.localCoord_inverseOn_eq_of_isMapOut (hK t) hy (hgK t) hz
    have hσ : ∀ s : Side, s.sign = 1 ∨ s.sign = -1 := fun s => by cases s <;> simp [Side.sign]
    have hfree := fun (s : Side) t => Lib.N29_3M.free_of_extent hc h0 (hσ s) t
    have hedge : ∀ (s : Side) t, a.edge s t =
        limUnder (𝓝[>] (a.extent s t)) (fun r => (Lib.N29_3R.bv (gK t) (s.sign * r)).re) := by
      intro s t
      unfold HalfPath.edge limUnder
      congr 1
      refine Filter.map_congr ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      obtain ⟨ρ, hρ, hdisj⟩ := hfree s t (s.sign * r)
        (by rw [Lib.N29_3M.sign_mul_sign_mul (hσ s)]; exact hr)
      unfold HalfPath.survivingImage
      rw [hext t, Lib.N29_3M.limUnder_exterior_eq (hK t) (hgK t) (hgeq t) hρ hdisj]
    intro t ht
    have hne : (InteractingSLE.fillH (a.η '' Icc 0 t)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have h2 := Lib.N29_3.two_mul_eq_hcap hc (hydro_t t) (hK t)
      rw [(Lib.Hydro.hcapOf_eq_zero_iff _ (hK t)).2 h] at h2
      have : (a.cap t : ℝ) = 0 := by linarith
      exact ht.ne' (by exact_mod_cast this)
    rw [hedge, hedge]
    exact Lib.N29_3C.lt_edge (hK t) (hgK t) hne
      (Lib.N29_3M.extent_nonneg hc h0 (hσ .left) t) (Lib.N29_3M.extent_nonneg hc h0 (hσ .right) t)
      (hfree .left t) (hfree .right t)
  have tmpC (s : Side) :
      a.capContinuous (a.edge s) ∧ ∀ x, 0 ≤ s.sign*x → a.capContinuous (a.mark s x) := by
    have hydro_t := tmpHydro
    have hM := tmpM s
    have hfl := fun {t u : ℝ≥0} (h : a.cap t = a.cap u) => tmpFlat s h
    obtain ⟨hc, h0, him, hinf, hd⟩ := ha
    have hσ : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
    set σ := s.sign with hσdef
    have hσσ := Lib.N29_3M.sign_mul_self hσ
    have hK : ∀ t, InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t)) :=
      fun t => Lib.N29_3.isHPHull hc h0 t
    choose gK hgK using fun t => (hK t).exists_isMapOut
    have hext : ∀ t, a.exterior t = QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t) := by
      intro t
      unfold HalfPath.exterior HalfPath.track
      exact Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc t)
    have hgeq : ∀ t, EqOn (a.g t) (gK t) (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t)) := by
      intro t z hz
      have hy : Lib.Hydro.IsHydro (QuantumZipper.H \ InteractingSLE.fillH (a.η '' Icc 0 t))
          (a.cap t) (a.f t) := by
        have := hydro_t t; unfold HalfPath.hydro at this; rw [hext t] at this; exact this
      exact Lib.N29_3M.localCoord_inverseOn_eq_of_isMapOut (hK t) hy (hgK t) hz
    have hfree := fun t => Lib.N29_3M.free_of_extent hc h0 hσ t
    have hsurv : ∀ t (y : ℝ), a.extent s t < σ * y →
        a.survivingImage t y = (Lib.N29_3R.bv (gK t) y).re := by
      intro t y hy
      obtain ⟨ρ, hρ, hdisj⟩ := hfree t y hy
      unfold HalfPath.survivingImage
      rw [hext t, Lib.N29_3M.limUnder_exterior_eq (hK t) (hgK t) (hgeq t) hρ hdisj]
    have hedge : ∀ t, a.edge s t = σ * Lib.N29_3C.Esg a.η gK σ t := by
      intro t
      rw [← Lib.N29_3C.edge_eq_Esg hc h0 hσ hgK t]
      unfold HalfPath.edge limUnder
      congr 1
      refine Filter.map_congr ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hsurv t _ (by rw [Lib.N29_3M.sign_mul_sign_mul hσ]; exact hr)
    have hEl : ∀ t, Tendsto (Lib.N29_3C.Esg a.η gK σ) (𝓝[<] t) (𝓝 (Lib.N29_3C.Esg a.η gK σ t)) :=
      fun t => Lib.N29_3L.tendsto_Esg_left hc h0 hd hσ hgK t
    have hEc : ∀ t, ContinuousAt (Lib.N29_3C.Esg a.η gK σ) t := fun t =>
      Lib.N29_3C.continuousAt_Esg hc h0 hσ hgK (hEl t)
    have hκ : ∀ t (hK : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t))),
        2 * (a.cap t : ℝ) = Lib.Hydro.hcapOf _ hK :=
      fun t hK => Lib.N29_3.two_mul_eq_hcap hc (hydro_t t) hK
    have hκm := Lib.N29_3.monotone_kappa hc h0 hκ
    have hκc := Lib.N29_3.continuous_kappa hc h0 hκ
    -- a signed process, monotone, continuous and constant on flats, is continuous in the clock
    have hclock : ∀ b : ℝ≥0 → ℝ, Monotone (fun t => σ * b t) → Continuous (fun t => σ * b t) →
        (∀ t u, a.cap t = a.cap u → b t = b u) →
        ∀ t, Tendsto b (comap a.cap (𝓝 (a.cap t))) (𝓝 (b t)) := by
      intro b hbm hbc hbf t
      have h := (Lib.N29_3C.tendsto_comap_of_monotone hκm hκc hbm hbc
        (fun t u h => by rw [hbf t u h]) t).const_mul σ
      simp only [← mul_assoc, hσσ, one_mul] at h
      exact h
    refine ⟨tmpCapEdge s (hclock _ hM.1 ?_ fun t u h => (hfl h).1),
      fun x hx => tmpCapMark s x (hclock _ (hM.2 x hx) ?_
        fun t u h => (hfl h).2 x)⟩
    · refine continuous_iff_continuousAt.2 fun t => ?_
      simp only [hedge, ← mul_assoc, hσσ, one_mul]
      exact hEc t
    · have habs : |x| = σ * x := by
        rcases hσ with h | h
        · rw [h, one_mul] at hx ⊢; exact abs_of_nonneg hx
        · rw [h] at hx ⊢; rw [abs_of_nonpos (by linarith)]; ring
      have hm : ∀ v, (σ * x ≤ sSup (Lib.N29_3M.S a.η σ v) → a.mark s x v =
            σ * Lib.N29_3C.Esg a.η gK σ v) ∧
          (sSup (Lib.N29_3M.S a.η σ v) < σ * x → a.mark s x v = (Lib.N29_3R.bv (gK v) x).re) := by
        intro v
        refine ⟨fun h => ?_, fun h => ?_⟩
        · unfold HalfPath.mark; rw [if_pos (by rw [habs]; exact h), hedge v]
        · unfold HalfPath.mark; rw [if_neg (by rw [habs]; exact not_le.2 h), hsurv v x h]
      refine continuous_iff_continuousAt.2 fun t => ?_
      exact ((Lib.N29_3C.tendsto_mark hc h0 hσ hgK (hEc t) hm (hM.2 x hx)).const_mul σ)
  have hE : ∀ s, a.edge s 0 = 0 ∧ a.capContinuous (a.edge s) ∧
      Monotone (fun t => s.sign*a.edge s t) ∧
      ∀ x, 0 ≤ s.sign*x → a.mark s x 0 = x ∧ a.capContinuous (a.mark s x) ∧
        Monotone (fun t => s.sign*a.mark s x t) := fun s =>
    ⟨(tmpZero s).1, (tmpC s).1, (tmpM s).1, fun x hx =>
      ⟨(tmpZero s).2 x hx, (tmpC s).2 x hx, (tmpM s).2 x hx⟩⟩
  have hLR := tmpLR
  obtain ⟨hc, h0, him, hinf, hd⟩ := ha
  have hydro_t : ∀ t, a.hydro t (a.cap t) (a.f t) := by
    intro t
    have hex : ∃ p : NNReal × SphereMap, a.hydro t p.1 p.2 := by
      obtain ⟨hK, f, hf⟩ := IGBlueprint.Lib.HydroTrack.exists_isHydro_track hc t
        (fun s => him s) (by rw [h0]; rfl)
      exact ⟨(_, f), hf⟩
    exact Classical.epsilon_spec hex
  have hκ : ∀ t (hK : InteractingSLE.IsHPHull (InteractingSLE.fillH (a.η '' Icc 0 t))),
      2 * (a.cap t : ℝ) = Lib.Hydro.hcapOf _ hK :=
    fun t hK => Lib.N29_3.two_mul_eq_hcap hc (hydro_t t) hK
  have hext : ∀ t, a.exterior t = H \ InteractingSLE.fillH (a.η '' Icc 0 t) := fun t =>
    Lib.Hydro.diff_epsilon_isFilling (Lib.N29_3.isCompact_image hc t)
  refine ⟨hydro_t, Lib.N29_3.kappa_zero hc h0 hκ, Lib.N29_3.continuous_kappa hc h0 hκ,
    Lib.N29_3.monotone_kappa hc h0 hκ,
    fun t u h => by rw [hext, hext, Lib.N29_3.fillH_eq_of_kappa_eq hc h0 hκ h], hE, hLR, ?_⟩
  intro hinj
  have hinf' := Lib.N29_3.tendsto_norm_of_pole hinf
  refine ⟨Lib.N29_3.strictMono_kappa hc h0 hinj him hinf' hd hκ, ?_⟩
  obtain ⟨w, hw0, hwc, hw⟩ := Lib.N29_3.exists_driver hc h0 hinj him hinf' hd hκ
  refine ⟨w ∘ a.cap, ?_, ⟨w, hwc, rfl⟩, w, rfl, fun t => by rw [hext, hw]⟩
  show w (a.cap 0) = 0
  rw [Lib.N29_3.kappa_zero hc h0 hκ, hw0]

end IGBlueprint
