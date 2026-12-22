import IGBlueprint.Lib.N17_2Ends
import IGBlueprint.Lib.N25_6SlitChordChart
import IGBlueprint.Lib.N25_6SlitExterior

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE

/-- The real interval around the new tip consists entirely of old
bank and slit points. A reflected old positive anchor lies at its
right endpoint after the shift. -/
theorem slit_composed_old_bank {F L : SphereMap} {G : ℂ→ℂ}
    {K K' : Region} {A : Set ℂ} {a b l r U : ℝ}
    (hL : ∀ w∈Hbar,L (pt w)=pt (G (w+(U:ℂ))))
    (hBracket : a<U ∧ U<b)
    (hBank : ∀ y∈Icc a b,G y∈A ∪ (fun x:ℝ=>(x:ℂ)) '' Icc l r)
    (hOld : ∀ y∈Icc l r,F (realPt y)∈K)
    (hNew : K ∪ F '' (pt '' A)⊆K') :
    (∀ u∈Icc (a-U) (b-U),(F ∘ L) (realPt u)∈K') ∧
      (∀ᶠ u in 𝓝 (0:ℝ),(F ∘ L) (realPt u)∈K') := by
  have hRead (u:ℝ) (hu:u∈Icc (a-U) (b-U)) : (F ∘ L) (realPt u)∈K' := by
    have h : u+U∈Icc a b:=⟨by linarith [hu.1],by linarith [hu.2]⟩
    change F (L (pt u))∈K'
    rw [hL _ (by simp [Hbar]),←Complex.ofReal_add]
    rcases hBank (u+U) h with hA|⟨v,hv,he⟩
    · exact hNew (Or.inr ⟨pt (G ((u+U:ℝ):ℂ)),⟨_,hA,rfl⟩,by rw [Complex.ofReal_add]⟩)
    · rw [←he]
      exact hNew (Or.inl (hOld v hv))
  exact ⟨hRead,Filter.eventually_of_mem (Icc_mem_nhds (by linarith [hBracket.1] : a-U<0)
    (by linarith [hBracket.2] : 0<b-U)) hRead⟩

/-- At the receiving infinity a uniformly bounded displacement on
the real line preserves the original receiving bank. -/
theorem slit_composed_receiving_bank {F L : SphereMap} {G : ℂ→ℂ} {U a b M : ℝ}
    (hL : ∀ w∈Hbar,L (pt w)=pt (G (w+(U:ℂ))))
    (hLp : L pole=pole)
    (hFpole : ∃ v:ℝ,F pole=realPt v)
    (hOld : ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v)
    (hLeft : ∀ y≤a,∃ v:ℝ,G y=(v:ℂ))
    (hRight : ∀ y≥b,∃ v:ℝ,G y=(v:ℂ))
    (hM : ∀ w∈Hbar,‖G w-w‖≤M) :
    ∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,(F ∘ L) (exchange (realPt u))=realPt v := by
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.1 hOld
  let K:=|a|+|b|+|U|+|M|+r⁻¹+1
  have hK : 0<K:=by dsimp [K];positivity
  have hN : ∀ᶠ u in 𝓝 (0:ℝ), |u|<K⁻¹ := by
    exact Filter.eventually_of_mem (ball_mem_nhds (0:ℝ) (inv_pos.2 hK))
      fun u hu=>by simpa [Real.norm_eq_abs] using hu
  filter_upwards [hN] with u hu
  by_cases h0:u=0
  · rw [h0,show realPt 0=pt 0 from rfl,N17_2Ends.exchange_pt_zero]
    change ∃ v:ℝ,F (L pole)=realPt v
    rw [hLp]
    exact hFpole
  have hLarge : K < |(-u⁻¹:ℝ)| := by
    rw [abs_neg,abs_inv]
    exact (lt_inv_comm₀ hK (abs_pos.2 h0)).2 hu
  let y:ℝ:= -u⁻¹+U
  have hy : y≤a∨b≤y := by
    by_contra! h
    have hAbs : |y|≤|a|+|b|:=abs_le.2 ⟨by linarith [h.1,neg_abs_le a,abs_nonneg b],
      by linarith [h.2,le_abs_self b,abs_nonneg a]⟩
    have hh:=abs_sub y U
    rw [show y-U= -u⁻¹ by dsimp [y];ring] at hh
    dsimp [K] at hLarge
    linarith [abs_nonneg M,inv_pos.2 hr]
  obtain ⟨v,hv⟩:=hy.elim (hLeft y) (hRight y)
  have hV : r⁻¹ < |v| := by
    have h := hM (y:ℂ) (by simp [Hbar])
    rw [hv,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs] at h
    have h₁ := abs_sub y U
    have h₂ := abs_add_le v (y-v)
    rw [show v+(y-v)=y by ring,abs_sub_comm y v] at h₂
    rw [show y-U= -u⁻¹ by dsimp [y];ring] at h₁
    dsimp [K] at hLarge
    linarith [le_abs_self M,abs_nonneg a,abs_nonneg b]
  have hv0 : v≠0:=fun he=>by rw [he,abs_zero] at hV;exact (not_lt_of_ge (inv_pos.2 hr).le) hV
  have hnear : -v⁻¹∈ball (0:ℝ) r := by
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_neg,abs_inv]
    exact (inv_lt_comm₀ (abs_pos.2 hv0) hr).2 hV
  obtain ⟨q,hq⟩:=hR hnear
  refine ⟨q,?_⟩
  change F (L (exchange (pt (u:ℂ))))=realPt q
  rw [N6_3.exchange_pt (Complex.ofReal_ne_zero.2 h0),hL _ (by simp [Hbar])]
  have he : -(u:ℂ)⁻¹+(U:ℂ)=(y:ℂ):=by simp [y]
  rw [he,hv]
  rw [←hq]
  congr 1
  change pt (v:ℂ)=exchange (pt ((-v⁻¹:ℝ):ℂ))
  rw [N17_2Raw.exchange_pt (by exact Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero hv0)))]
  push_cast
  simp

end IGBlueprint.Lib.N25_6
