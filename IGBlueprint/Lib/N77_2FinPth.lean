import IGBlueprint.Lib.N77_2FinStb
import IGBlueprint.Lib.N37_4FinCrdMid

/-! The path of the ray over a line is the projection of the packed line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_1

variable {e : PlaneRay}

local notation "I" => unitInterval

/-- A strictly increasing function of the points between the ends, extended to the ends. -/
theorem exists_iso {g : ℝ → ℝ} (hg : StrictMono g) (hm : ∀ t, g t ∈ Ioo (0 : ℝ) 1) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, g t = x) :
    ∃ E : I ≃o I, E 0 = 0 ∧ E 1 = 1 ∧ ∀ t, (E ⟨sig t,sig_mem t⟩ : ℝ) = g t := by
  classical
  have hmid (u : I) (h0 : u ≠ 0) (h1 : u ≠ 1) : ∃ t, sig t = u := sig_onto
    ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  let F : I → I := fun u => if u = 0 then 0 else if u = 1 then 1 else
    ⟨g (Real.log ((u : ℝ)/(1-u))),(hm _).1.le,(hm _).2.le⟩
  have F0 : F 0 = 0 := by simp [F]
  have F1 : F 1 = 1 := by simp [F]
  have Fs (t : ℝ) : F ⟨sig t,sig_mem t⟩ = ⟨g t,(hm t).1.le,(hm t).2.le⟩ := by
    have a0 : (⟨sig t,sig_mem t⟩ : I) ≠ 0 := fun h => (sig_pos t).ne' (congrArg Subtype.val h)
    have a1 : (⟨sig t,sig_mem t⟩ : I) ≠ 1 := fun h => (sig_lt_one t).ne (congrArg Subtype.val h)
    simp only [F,a0,a1,ite_false,log_sig]
  have hF : StrictMono F := by
    intro u v huv
    have hv0 : v ≠ 0 := fun h => by rw [h] at huv; exact not_lt_of_ge u.2.1 huv
    have hu1 : u ≠ 1 := fun h => by rw [h] at huv; exact not_lt_of_ge v.2.2 huv
    by_cases hu : u = 0
    · rw [hu,F0]
      by_cases hv : v = 1
      · rw [hv,F1]; exact zero_lt_one
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]; exact (hm t).1
    · obtain ⟨s,hs'⟩ := hmid u hu hu1
      rw [show u = ⟨sig s,sig_mem s⟩ from Subtype.ext hs'.symm,Fs]
      by_cases hv : v = 1
      · rw [hv,F1]; exact (hm s).2
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]
        refine hg (sig_strictMono.lt_iff_lt.1 ?_)
        rw [hs',ht]; exact huv
  have hFs : Function.Surjective F := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0,hv0 ▸ F0⟩
    by_cases hv1 : v = 1
    · exact ⟨1,hv1 ▸ F1⟩
    obtain ⟨t,ht⟩ := hs v ⟨lt_of_le_of_ne v.2.1 fun h => hv0 (Subtype.ext h.symm),lt_of_le_of_ne v.2.2 fun h => hv1 (Subtype.ext h)⟩
    exact ⟨⟨sig t,sig_mem t⟩,by rw [Fs]; exact Subtype.ext ht⟩
  exact ⟨hF.orderIsoOfSurjective F hFs,F0,F1,fun t => congrArg Subtype.val (Fs t)⟩

/-- **The path of the ray over a line.** -/
theorem path_of_line {a : Passage} (ha : ProperLine a.pos) (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (c : ℝ ≃o ℝ) (hc : ∀ t, e.η t = Complex.exp (a.pos (c t))) :
    e.path = a.packedLine.map expPacked := by
  obtain ⟨φ,h⟩ := packed_par ha
  have hsI (t : ℝ) : sig t ∈ Ioo (0 : ℝ) 1 := ⟨sig_pos t,sig_lt_one t⟩
  have m0 : (0 : ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  have m1 : (1 : ℝ) ∈ I := ⟨zero_le_one,le_rfl⟩
  obtain ⟨E,E0,E1,Es⟩ := exists_iso (g := fun t => φ (sig (c t)))
    (fun s t hst => h.mono (sig_mem _) (sig_mem _) (sig_strictMono (c.strictMono hst)))
    (fun t => ⟨h.zero ▸ h.mono m0 (sig_mem _) (sig_pos _),h.one ▸ h.mono (sig_mem _) m1 (sig_lt_one _)⟩)
    fun x hx => by
      obtain ⟨u,hu,hux⟩ := h.surj x ⟨hx.1.le,hx.2.le⟩
      obtain ⟨t,rfl⟩ := sig_onto (x := u) ⟨lt_of_le_of_ne hu.1 fun h0 => by rw [←h0,h.zero] at hux; exact hx.1.ne hux,
        lt_of_le_of_ne hu.2 fun h1 => by rw [h1,h.one] at hux; exact hx.2.ne' hux⟩
      exact ⟨c.symm t,by simp only [OrderIso.apply_symm_apply,hux]⟩
  let q : RawCurve := (rawPath hg ht).comp ⟨E.symm,E.symm.continuous⟩
  have hq (u : I) : q (E u) = expPacked (a.packedLine.run (E u)) := by
    have h1 : q (E u) = pathFun e u := by
      change rawPath hg ht (E.symm (E u)) = _
      rw [OrderIso.symm_apply_apply]; rfl
    rw [h1]
    by_cases hu0 : u = 0
    · rw [hu0,E0]
      have : a.packedLine.run ((0 : I) : ℝ) = pt (-1) := by
        have := h.run 0 m0
        rw [h.zero,lineArc_zero] at this
        exact this
      rw [this]
      exact (pathFun_zero e).trans N42_4Fin.expPacked_neg.symm
    by_cases hu1 : u = 1
    · rw [hu1,E1]
      have : a.packedLine.run ((1 : I) : ℝ) = pt 1 := by
        have := h.run 1 m1
        rw [h.one,lineArc_one] at this
        exact this
      rw [this]
      have h2 : pathFun e ((1 : I) : ℝ) = pole := by
        change pathFun e 1 = pole
        unfold pathFun
        simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num,lt_irrefl,↓reduceIte]
      rw [h2]
      exact N42_4Fin.expPacked_one.symm
    obtain ⟨t,ht'⟩ := sig_onto (x := u) ⟨lt_of_le_of_ne u.2.1 fun h => hu0 (Subtype.ext h.symm),
      lt_of_le_of_ne u.2.2 fun h => hu1 (Subtype.ext h)⟩
    obtain rfl : u = ⟨sig t,sig_mem t⟩ := Subtype.ext ht'.symm
    rw [Es,h.run _ (sig_mem _),N37_4Fin.exp_arc (hsI _)]
    change pathFun e (sig t) = _
    rw [pathFun_sig,hc]
    congr 3
    exact (log_sig (c t)).symm
  have h2 : a.packedLine.map expPacked = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun u => by
    have := hq (E.symm u)
    rwa [OrderIso.apply_symm_apply] at this
  rw [h2,path_eq_ofRaw hg ht]
  exact Quot.sound (N1_2.matchCost_eq_zero_of E fun u => by
    change _ = rawPath hg ht (E.symm (E u))
    rw [OrderIso.symm_apply_apply])

/-- **A line below its next translate has the stub geometry.** -/
theorem stub_of_lift {a : Passage} {A : Curve} (h : Cuts a.pos) (hA : a.lifts A) : ∃ (e : PlaneRay) (c : ℝ ≃o ℝ),
    Banked e ∧ Rep e ∧ (∀ t, e.η t = Complex.exp (a.pos (c t))) ∧ e.path = A := by
  obtain ⟨e,c,h1,h2,h3⟩ := h.exists_banked
  have ht : Tendsto e.η atTop (Bornology.cobounded ℂ) := by
    have h4 : e.η = (Complex.exp ∘ a.pos) ∘ c := funext h2
    rw [h4]
    exact h.fut.inf.comp c.tendsto_atTop
  exact ⟨e,c,⟨h1.gen,ht,h3⟩,h1,h2,(path_of_line h.line h1.gen ht c h2).trans hA.2⟩

end IGBlueprint.Lib.N77_2Fin
