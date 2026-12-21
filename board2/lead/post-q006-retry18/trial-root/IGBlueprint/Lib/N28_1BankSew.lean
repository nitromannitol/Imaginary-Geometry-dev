import IGBlueprint.Lib.N28_1RightContacts
import IGBlueprint.Lib.N28_1WindowEnd

/-! The single-step original bank invariant with the actual radial
inverse sewing. Its geometric inputs are the interval route and real
traversal furnished by the short-window frontier lemmas. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N28_1BankSew
open N23_1 RadSew N28_1BankState N28_1BankAccessStep N28_1BankContactStep

/-- The local strands, including their deck translates, project to the
actual new physical trace after sewing through the old chart. -/
def localStrands (U : Angle) (t : ℝ≥0) : Set ℂ :=
  {z | ∃ r≤t, Complex.exp (Complex.I*z)=radialTip U r}

/-- Append one real-access traversal and the associated actual contacts
at the old bank. This uses no harmonic measure comparison. -/
theorem bank_step_of_route {W g : Angle} {s t τ : ℝ≥0} {a b l q : ℝ}
    {x : ℝ→ℝ} {c : ℝ≥0→ℝ}
    (hW : Continuous W) (hgen : ∀ r≤ s+t,diskGenerated W r)
    (hlocal : ∀ r≤t,diskGenerated (shiftW W s) r)
    (hg : g s∈Icc (0:ℝ) (2*π)) (hg' : g (s+t)∈Ioo (0:ℝ) (2*π))
    (hl : l∈Ico 0 (2*π)) (hb : b∈Ioc (W s+g s) (W s+2*π))
    (hmono : StrictMonoOn x (Ioo (W s+g s) b))
    (hbij : BijOn x (Ioo (W s+g s) b) (Ioo l (2*π)))
    (hread : ∀ θ∈Ioo (W s+g s) b,radialInv W s (cis θ)=cis (W 0+x θ))
    (hrest : ∀ θ∈Icc (W s) (W s+2*π),θ∉Ioo (W s+g s) b→
      radialInv W s (cis θ)∈radialTip W '' Icc 0 s)
    (hcm : StrictMonoOn c (hits W s))
    (hc : ∀ u∈hits W s,c u∈Ioc 0 l ∧ radialTip W u=cis (W 0+c u))
    (hτ : τ≤t) (hτc : radialTip (shiftW W s) τ∈circle)
    (hlast : ∀ r≤t,radialTip (shiftW W s) r∈circle→r≤τ)
    (ha : a=if τ=0 then W s+g s else (radialCoverTip (shiftW W s) τ).re)
    (hcontacts : ∀ r∈Ioc 0 t,(radialCoverTip (shiftW W s) r).im=0→
      (radialCoverTip (shiftW W s) r).re∈Ioo (W s+g s) b)
    (horder : ∀ r∈Ioc 0 t,(radialCoverTip (shiftW W s) r).im=0→
      ∀ v<r,(radialCoverTip (shiftW W s) v).im=0→
        (radialCoverTip (shiftW W s) v).re<(radialCoverTip (shiftW W s) r).re)
    (hqe : q≤W (s+t)+2*π) (hfq : W (s+t)+g (s+t)<q)
    (hRoute : MapsTo (fun θ : ℝ=>radialCoverInv (shiftW W s) t θ)
      (Icc (W (s+t)) (W (s+t)+2*π))
      (localStrands (shiftW W s) t ∪ Complex.ofReal '' Icc (W s) (W s+g s) ∪
        Complex.ofReal '' Icc a (W s+2*π)))
    (hInj : InjOn (fun θ : ℝ=>radialCoverInv (shiftW W s) t θ)
      (Icc (W (s+t)) (W (s+t)+2*π)))
    (hReal : MapsTo (fun θ : ℝ=>radialCoverInv (shiftW W s) t θ)
      (Icc (W (s+t)+g (s+t)) q) (Complex.ofReal '' Icc a (W s+2*π)))
    (hMono : StrictMonoOn (fun θ : ℝ=>(radialCoverInv (shiftW W s) t θ).re)
      (Icc (W (s+t)+g (s+t)) q))
    (hImage : (fun θ : ℝ=>(radialCoverInv (shiftW W s) t θ).re) ''
      Icc (W (s+t)+g (s+t)) q=Icc a (W s+2*π))
    (hForce : radialCoverInv (shiftW W s) t (W (s+t)+g (s+t))=(a:ℂ))
    (hEnd : radialCoverInv (shiftW W s) t q=((W s+2*π:ℝ):ℂ)) :
    BankState W g (s+t) := by
  let U := shiftW W s
  let L := radialCoverTip U
  let K₀ := radialTip W '' Icc 0 s
  let K₁ := radialTip W '' Icc 0 (s+t)
  let G : ℝ→ℂ := fun θ=>radialCoverInv U t θ
  have hUc := continuous_shiftW hW s
  have hgs := hgen s le_self_add
  have hkeep : K₀⊆K₁ := image_mono (Icc_subset_Icc_right le_self_add)
  have hcis (v : ℝ) : Complex.exp (Complex.I*(v:ℂ))=cis v := by unfold cis;rw [mul_comm]
  have hproj (r : ℝ≥0) (hr : r≤t) : radialTip W (s+r)=radialInv W s (radialTip U r) :=
    radialTip_add hW hgs.1 (hlocal r hr).1
  have hLoc : ∀ z∈localStrands U t,radialInv W s (Complex.exp (Complex.I*z))∈K₁ := by
    intro z hz
    obtain ⟨r,hr,hz⟩ := hz
    rw [hz,←hproj r hr]
    exact ⟨s+r,⟨zero_le _,add_le_add_left hr s⟩,rfl⟩
  have hSew (θ : ℝ) (hθ : θ∈Icc (W (s+t)) (W (s+t)+2*π)) :
      radialInv W (s+t) (cis θ)=radialInv W s (Complex.exp (Complex.I*G θ)) := by
    rw [radialInv_add_closure hW hgs.1 (hlocal t le_rfl).1 (mem_closure_D_cis _)]
    rw [show Complex.exp (Complex.I*G θ)=radialInv U t (cis θ) by
      rw [show G θ=radialCoverInv U t θ from rfl,
        (radialCoverInv_spec hUc (hlocal t le_rfl)).2.2.2.2.2.1 (θ:ℂ) (by simp),hcis]]
  have hτreal : (L τ).im=0 := cover_real_of_radial_circle hUc (hlocal τ hτ) hτc
  have hfa : W s+g s≤a := by
    by_cases hz : τ=0
    · simp [ha,hz]
    · rw [ha,if_neg hz];exact (hcontacts τ ⟨bot_lt_iff_ne_bot.2 hz,hτ⟩ hτreal).1.le
  have hab : a<b := by
    by_cases hz : τ=0
    · simpa [ha,hz] using hb.1
    · rw [ha,if_neg hz];exact (hcontacts τ ⟨bot_lt_iff_ne_bot.2 hz,hτ⟩ hτreal).2
  have hLast : radialInv W s (cis a)∈K₁ := by
    by_cases hz : τ=0
    · rw [ha,if_pos hz]
      exact hkeep (hrest _ ⟨by linarith [hg.1],by linarith [hg.2]⟩ (fun he=>lt_irrefl _ he.1))
    · rw [ha,if_neg hz,←radialTip_eq_cis_of_cover_real hUc (hlocal τ hτ) hτreal,←hproj τ hτ]
      exact ⟨s+τ,⟨zero_le _,add_le_add_left hτ s⟩,rfl⟩
  obtain ⟨b',hb',x',hm',hj',hr',hh'⟩ := access_step
    (show W s≤W s+g s by linarith [hg.1]) hfa hab hb.2
    (show W (s+t)≤W (s+t)+g (s+t) by linarith [hg'.1]) hfq hqe
    hmono hbij hread hrest hkeep hSew hLoc hLast hRoute hInj hReal hMono hImage hForce hEnd
  let y (u : ℝ≥0) := (L (u-s)).re
  have hnew (u : ℝ≥0) (hu : u∈hits W (s+t)) (hsu : s<u) :
      u-s∈Ioc 0 t ∧ (L (u-s)).im=0 ∧ radialTip W u=radialInv W s (cis (y u)) := by
    let r := u-s
    have hpos : 0<r := tsub_pos_of_lt hsu
    have hr : r≤t := tsub_le_iff_right.2 (by simpa [add_comm] using hu.1.2)
    have hu' : s+r=u := add_tsub_cancel_of_le hsu.le
    have hlocalc : radialTip U r∈circle := by
      have hcl := radialInv_mem_closure hUc (hlocal r hr).1 (mem_closure_D_cis (U r))
      have hnot : radialTip U r∉D := by
        intro hD
        have hp := radialInv_mem_D hW hD
        rw [←hproj r hr,hu'] at hp
        exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hu.2).ge) (mem_ball_zero_iff.1 hp)
      change radialTip U r∈closure D at hcl
      rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
      rw [D,mem_ball_zero_iff,not_lt] at hnot
      exact mem_sphere_zero_iff_norm.2 (le_antisymm hcl hnot)
    have hre := cover_real_of_radial_circle hUc (hlocal r hr) hlocalc
    refine ⟨⟨hpos,hr⟩,hre,?_⟩
    calc
      radialTip W u=radialTip W (s+r) := congrArg (radialTip W) hu'.symm
      _=radialInv W s (radialTip U r) := hproj r hr
      _=radialInv W s (cis (y u)) := by rw [radialTip_eq_cis_of_cover_real hUc (hlocal r hr) hre];rfl
  have hnewread (u : ℝ≥0) (hu : u∈hits W (s+t)) (hsu : s<u) :
      y u∈Ioc (W s+g s) a ∧ radialTip W u=cis (W 0+x (y u)) := by
    obtain ⟨hr,hre,hphysical⟩ := hnew u hu hsu
    have hY := hcontacts (u-s) hr hre
    have hcircle : radialTip U (u-s)∈circle := by
      rw [radialTip_eq_cis_of_cover_real hUc (hlocal _ hr.2) hre]
      exact mem_sphere_zero_iff_norm.2 (norm_cis _)
    have hle := hlast (u-s) hr.2 hcircle
    have hτpos : τ≠0 := ne_of_gt (hr.1.trans_le hle)
    have hYa : y u≤a := by
      rw [ha,if_neg hτpos]
      rcases eq_or_lt_of_le hle with h|h
      · simp [y,h]
      · exact (horder τ ⟨bot_lt_iff_ne_bot.2 hτpos,hτ⟩ hτreal _ h hre).le
    exact ⟨⟨hY.1,hYa⟩,hphysical.trans (hread _ hY)⟩
  have hnewmono : StrictMonoOn y (hits W (s+t)∩Ioi s) := by
    intro u hu v hv huv
    have hsub : u-s<v-s := (tsub_lt_tsub_iff_right hu.2.le).2 huv
    exact horder (v-s) (hnew v hv.1 hv.2).1 (hnew v hv.1 hv.2).2.1
      (u-s) hsub (hnew u hu.1 hu.2).2.1
  obtain ⟨hl',c',hcm',hc'⟩ := contact_step hl hfa hab hmono hbij hcm hc y hnewread hnewmono
  exact ⟨if a=W s+g s then l else x a,b',x',c',hl',hb',hm',hj',hr',hh',hcm',hc'⟩

end IGBlueprint.Lib.N28_1BankSew

#print axioms IGBlueprint.Lib.N28_1BankSew.localStrands
#print axioms IGBlueprint.Lib.N28_1BankSew.bank_step_of_route
