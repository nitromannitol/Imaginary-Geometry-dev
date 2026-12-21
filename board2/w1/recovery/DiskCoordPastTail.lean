
/-- The surviving domain and image at earlier clocks are determined by
the current radial history. -/
theorem diskMapRead_past {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {s t : ℝ≥0} (hst : s≤t) (z : ℂ) :
    (z∈radialDomain (decodeAngle (encodePast r t).1) s ↔ z∈r.dom s) ∧
      (z∈r.dom s → diskMapRead ((encodePast r t).1,s,z)=r.g s z) := by
  let W := decodeAngle (encodePast r t).1
  have hW : EqOn W r.W (Iic s) := by
    intro u hu
    change decodeAngle (enc (fun v => r.W (min t v))) u=r.W u
    have hwc : Continuous (fun v => r.W (min t v)) := hc.1.comp (continuous_const.min continuous_id)
    rw [decodeAngle_enc hwc]
    change r.W (min t u)=r.W u
    rw [min_eq_right (hu.trans hst)]
  have he : z∈radialDomain W s ↔ z∈r.dom s := by
    constructor <;> rintro ⟨y,hy⟩
    · exact ⟨y,(diskSol_congr_driver hW).1 hy⟩
    · exact ⟨y,(diskSol_congr_driver hW).2 hy⟩
  refine ⟨he,fun hz => ?_⟩
  obtain ⟨y,hy⟩ := hz
  unfold diskMapRead
  change (if z∈radialDomain W s then radialMap W s z else 0)=r.g s z
  rw [if_pos (he.2 ⟨y,hy⟩),radialMap_eq ((diskSol_congr_driver hW).2 hy)]
  exact (radialMap_eq hy).symm

theorem decodeRadial_encodePast {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i)) (t : ℝ≥0) :
    decodeRadial (encodePast r t)=⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩ := by
  let r' : Radial := ⟨(r.past t).1,(r.past t).2.1,(r.past t).2.2⟩
  change decodeRadial (encodeRadial r')=r'
  apply decodeRadial_encode
  exact ⟨hc.1.comp (continuous_const.min continuous_id),fun i => (hc.2 i).comp (continuous_const.min continuous_id)⟩

theorem diskImageRead_past {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    {s t : ℝ≥0} (hst : s≤t) {z : ℂ} (hz : z∈r.dom s) :
    diskImageRead z (encodePast r t,s)=r.g s z*cis (-r.W s) := by
  unfold diskImageRead
  rw [show diskMapRead ((encodePast r t).1,s,z)=r.g s z from (diskMapRead_past hc hst z).2 hz]
  rw [decodeRadial_encodePast hc]
  change r.g s z*cis (-r.W (min t s))=_
  rw [min_eq_right hst]

/-- The full finite-variation coordinate read at its own clock uses
only the past, including both integrated logarithms. -/
theorem diskCoordRead_past (a : CircleWord) (q : ℝ) {r : Radial} (hc : Continuous r.W ∧ ∀ i,Continuous (r.V i))
    (B : Angle) (z : ℂ) (t : ℝ≥0) (hz : z∈r.dom t) :
    diskCoordRead a q z ((encodePast r t,t),B t)=diskCoordAt a q r B z t := by
  have hW := contW hc.1 t
  unfold diskCoordRead diskCoordAt
  simp only [Prod.fst,Prod.snd,decodeRadial_encodePast hc]
  change (r.W (min t t)-Real.sqrt q*B t,fun i : a.Idx => r.V i.val (min t t),diskMapRead ((encodePast r t).1,t,z),_,_)=_
  rw [min_self,(diskMapRead_past hc le_rfl z).2 hz]
  have hR := radialMap_logRatio_integral hW hz
  have hD := radialMap_logDeriv_integral hW hz
  change logRatio (r.dom t) (r.g t) t z=_ at hR
  change logDeriv (r.dom t) (r.g t) t z=_ at hD
  rw [hR,hD]
  have hI (u : ℝ) (hu : u∈uIcc 0 (t:ℝ)) : diskImageRead z (encodePast r t,u.toNNReal)=radialImageFactor r.W u z := by
    rw [uIcc_of_le (show (0:ℝ)≤(t:ℝ) from t.2)] at hu
    have hst := Real.toNNReal_le_iff_le_coe.2 hu.2
    exact diskImageRead_past hc hst (radial_dom_subset_before hst hz)
  have h1 : (∫ u in (0:ℝ)..t,radQ (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radQ (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radQ (hI u hu)
  have h2 : (∫ u in (0:ℝ)..t,radialDerivFactor (diskImageRead z (encodePast r t,u.toNNReal)))=
      ∫ u in (0:ℝ)..t,radialDerivFactor (radialImageFactor r.W u z) := intervalIntegral.integral_congr fun u hu => congrArg radialDerivFactor (hI u hu)
  rw [h1,h2]
