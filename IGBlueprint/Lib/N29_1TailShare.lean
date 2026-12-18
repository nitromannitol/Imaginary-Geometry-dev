import IGBlueprint.Lib.N29_1TailClock
import IGBlueprint.Lib.N24_5K

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint N24_5 N24_5Ray N4_3Rep

local notation "I" => unitInterval

/-- A transient ray's actual raw path starts at zero and ends at infinity, hence
its clock is positive. A nonzero finite ray value gives an interior cut clock. -/
theorem ray_tail_clock {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) {s : ℝ} (hs : e.η s ≠ 0) :
    let p := rawPath hg ht
    let u : I := ⟨sig s, sig_mem s⟩
    0 < Curve.clock p 1 ∧ (Phi p u : ℝ) ∈ Ioo 0 1 := by
  intro p u
  have hp0 : p 0 = pt 0 := pathFun_zero _
  have hp1 : p 1 = pole := by change pathFun e 1 = pole; simp [pathFun]
  have hpu : p u = pt (e.η s) := pathFun_sig _ _
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · have he := eq_of_clock_eq p (a := 0) (b := 1) unitInterval.nonneg' (by rw [clock_zero]; exact h)
      rw [hp0, hp1] at he
      exact (OnePoint.coe_ne_infty _ he).elim
  have hφ0 : Phi p u ≠ 0 := by
    intro h0
    have he := eq_of_Phi_eq p hL (h0.trans (Phi_zero p hL).symm)
    rw [hpu, hp0] at he
    exact hs (OnePoint.coe_injective he)
  have hφ1 : Phi p u ≠ 1 := by
    intro h1
    have he := eq_of_Phi_eq p hL (h1.trans (Phi_one p hL).symm)
    rw [hpu, hp1] at he
    exact OnePoint.coe_ne_infty _ he
  refine ⟨hL, ⟨lt_of_le_of_ne (Phi p u).2.1 ?_, lt_of_le_of_ne (Phi p u).2.2 ?_⟩⟩
  · exact fun h => hφ0 (Subtype.ext h.symm)
  · exact fun h => hφ1 (Subtype.ext h)

private theorem tailMap_strict {s : I} (hs : (s : ℝ) < 1) : StrictMono (tailMap s) := by
  intro x y hxy
  change (s : ℝ) + (1-(s : ℝ))*(x : ℝ) < (s : ℝ) + (1-(s : ℝ))*(y : ℝ)
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  have hpos : 0 < 1-(s : ℝ) := sub_pos.2 hs
  exact add_lt_add_right (mul_lt_mul_of_pos_left hxy' hpos) _

private theorem tailMap_zero (s : I) : tailMap s 0 = s := by
  apply Subtype.ext
  change (s : ℝ)+(1-(s : ℝ))*0 = s
  ring

private theorem tailMap_one (s : I) : tailMap s 1 = 1 := by
  apply Subtype.ext
  change (s : ℝ)+(1-(s : ℝ))*1 = 1
  ring

/-- An increasing onto correspondence of two forward capacity rays produces
exactly a shared directed tail in the frozen curve representation. -/
theorem common_tail_of_forward_match {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (hte : Tendsto e.η atTop (Bornology.cobounded ℂ)) (htf : Tendsto f.η atTop (Bornology.cobounded ℂ))
    {s t : ℝ} (hs : e.η s ≠ 0) (ht : f.η t ≠ 0)
    {R : ℝ → ℝ} (hmono : StrictMonoOn R (Ici s)) (h0 : R s = t)
    (hsurj : SurjOn R (Ici s) (Ici t)) (hpos : ∀ r ∈ Ici s, e.η r = f.η (R r)) :
    STail e.path f.path := by
  let p := rawPath he hte
  let q := rawPath hf htf
  let a : I := ⟨sig s, sig_mem s⟩
  let b : I := ⟨sig t, sig_mem t⟩
  let A := tailMap a
  let B := tailMap b
  have ha := sig_lt_one s
  have hb := sig_lt_one t
  have hAm : StrictMono A := tailMap_strict ha
  have hBm : StrictMono B := tailMap_strict hb
  have hA0 : A 0 = a := tailMap_zero _
  have hB0 : B 0 = b := tailMap_zero _
  have hA1 : A 1 = 1 := tailMap_one _
  have hB1 : B 1 = 1 := tailMap_one _
  let T := fun u : I => Real.log ((A u : ℝ)/(1-(A u : ℝ)))
  let U := fun u : I => Real.log ((B u : ℝ)/(1-(B u : ℝ)))
  have hApos (u : I) : 0 < (A u : ℝ) := by
    have h := hAm.monotone (show (0 : I) ≤ u from u.2.1)
    rw [hA0] at h
    exact (sig_pos s).trans_le h
  have hBpos (u : I) : 0 < (B u : ℝ) := by
    have h := hBm.monotone (show (0 : I) ≤ u from u.2.1)
    rw [hB0] at h
    exact (sig_pos t).trans_le h
  have hA_lt (u : I) (hu : u ≠ 1) : (A u : ℝ) < 1 := by
    have h := hAm (lt_of_le_of_ne (show u ≤ 1 from u.2.2) hu)
    rw [hA1] at h
    exact h
  have hB_lt (u : I) (hu : u ≠ 1) : (B u : ℝ) < 1 := by
    have h := hBm (lt_of_le_of_ne (show u ≤ 1 from u.2.2) hu)
    rw [hB1] at h
    exact h
  have hT (u : I) (hu : u ≠ 1) : sig (T u) = (A u : ℝ) :=
    sig_log (hApos u) (hA_lt u hu)
  have hU (u : I) (hu : u ≠ 1) : sig (U u) = (B u : ℝ) :=
    sig_log (hBpos u) (hB_lt u hu)
  have hTs (u : I) (hu : u ≠ 1) : s ≤ T u := sig_strictMono.le_iff_le.1 (by
    rw [hT u hu, ← show (A 0 : ℝ) = sig s from congrArg Subtype.val hA0]
    exact hAm.monotone u.2.1)
  have hUt (u : I) (hu : u ≠ 1) : t ≤ U u := sig_strictMono.le_iff_le.1 (by
    rw [hU u hu, ← show (B 0 : ℝ) = sig t from congrArg Subtype.val hB0]
    exact hBm.monotone u.2.1)
  have hRge (r : ℝ) (hr : s ≤ r) : t ≤ R r := by
    rw [← h0]
    exact hmono.monotoneOn (mem_Ici.2 le_rfl) hr hr
  let ψ : I → I := fun u => if hu : u = 1 then 1 else
    ⟨(sig (R (T u)) - sig t)/(1-sig t),
      ⟨div_nonneg (sub_nonneg.2 (sig_strictMono.monotone (hRge _ (hTs u hu)))) (sub_nonneg.2 hb.le),
        (div_le_one (sub_pos.2 hb)).2 (by linarith [sig_lt_one (R (T u))])⟩⟩
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hψtime (u : I) (hu : u ≠ 1) : (B (ψ u) : ℝ) = sig (R (T u)) := by
    simp only [ψ, dif_neg hu]
    change sig t + (1-sig t)*((sig (R (T u))-sig t)/(1-sig t)) = _
    field_simp [sub_ne_zero.2 hb.ne']
    ring
  have hψm : StrictMono ψ := by
    intro u v huv
    have hu : u ≠ 1 := ne_of_lt (huv.trans_le v.2.2)
    apply hBm.lt_iff_lt.1
    change (B (ψ u) : ℝ) < (B (ψ v) : ℝ)
    rw [hψtime u hu]
    by_cases hv : v = 1
    · rw [hv, hψ1, hB1]
      exact sig_lt_one _
    · rw [hψtime v hv]
      apply sig_strictMono
      apply hmono (hTs u hu) (hTs v hv)
      apply sig_strictMono.lt_iff_lt.1
      rw [hT u hu, hT v hv]
      exact hAm huv
  have hψs : Function.Surjective ψ := by
    intro v
    by_cases hv : v = 1
    · exact ⟨1, hψ1.trans hv.symm⟩
    obtain ⟨r, hr, hRr⟩ := hsurj (hUt v hv)
    let u : I := ⟨(sig r - sig s)/(1-sig s),
      ⟨div_nonneg (sub_nonneg.2 (sig_strictMono.monotone hr)) (sub_nonneg.2 ha.le),
        (div_le_one (sub_pos.2 ha)).2 (by linarith [sig_lt_one r])⟩⟩
    have hu : u ≠ 1 := by
      intro hu
      have hh := congrArg Subtype.val hu
      change (sig r - sig s)/(1-sig s) = 1 at hh
      have hh' := (div_eq_iff (sub_ne_zero.2 ha.ne')).1 hh
      linarith [sig_lt_one r]
    have hAu : (A u : ℝ) = sig r := by
      change sig s+(1-sig s)*((sig r-sig s)/(1-sig s)) = sig r
      field_simp [sub_ne_zero.2 ha.ne']
      ring
    have hTu : T u = r := sig_strictMono.injective ((hT u hu).trans hAu)
    refine ⟨u, hBm.injective (Subtype.ext ?_)⟩
    rw [hψtime u hu, hTu, hRr, hU v hv]
  let E := hψm.orderIsoOfSurjective ψ hψs
  have hcost : matchCost (p.comp A) (q.comp B) = 0 := N1_2.matchCost_eq_zero_of E fun u => by
    change pathFun e (A u) = pathFun f (B (ψ u))
    by_cases hu : u = 1
    · rw [hu, hA1, hψ1, hB1]
      simp [pathFun]
    · rw [← hT u hu, pathFun_sig, hpos (T u) (hTs u hu)]
      rw [hψtime u hu]
      exact (pathFun_sig _ _).symm
  obtain ⟨hpL, hpφ⟩ := ray_tail_clock he hte hs
  obtain ⟨hqL, hqφ⟩ := ray_tail_clock hf htf ht
  refine ⟨Phi p a, hpφ, Phi q b, hqφ, ?_⟩
  rw [path_eq_ofRaw he hte, path_eq_ofRaw hf htf,
    ← raw_tail_eq_part hpL a hpφ.2, ← raw_tail_eq_part hqL b hqφ.2]
  exact Quot.sound hcost

end IGBlueprint.Lib.N29_1
