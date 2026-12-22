import IGBlueprint.Lib.N24_3ExitPathClock

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0

/-- The Borel inverse capacity clock is the inverse of the actual
order isomorphism. Clipping it recovers exactly the physical source
prefix at every earlier target time. -/
theorem cut_clock_orderIso {θ : PlaneRay × ℝ → ℝ} {e : PlaneRay} {T : ℝ}
    (hθc : ContinuousOn (fun s=>θ (e,s)) (Iic T))
    (hθm : StrictMonoOn (fun s=>θ (e,s)) (Iic T))
    (hθb : Tendsto (fun s=>θ (e,s)) atBot atBot) :
    ∃ σ : ℝ ≃o ℝ,σ (θ (e,T))=T ∧
      (∀ s≤T,σ (θ (e,s))=s) ∧
      (∀ t,cutSourceTime θ (e,T) t=min T (σ t)) := by
  obtain ⟨_,hm,hs⟩ := cutImageClock_properties hθc hθm hθb
  let f := fun s=>cutImageClock θ ((e,T),s)
  let F := hm.orderIsoOfSurjective f hs
  let σ := F.symm
  have he (s : ℝ) (hs : s≤T) : F s=θ (e,s) := by
    change θ (e,min s T)+max 0 (s-T)=θ (e,s)
    rw [min_eq_left hs,max_eq_left (sub_nonpos.2 hs),add_zero]
  have hσ (s : ℝ) (hs : s≤T) : σ (θ (e,s))=s := by rw [←he s hs];exact F.symm_apply_apply s
  refine ⟨σ,hσ T le_rfl,hσ,?_⟩
  intro t
  have h := inverseClockRead_eq (θ:=cutImageClock θ) (e:=(e,T)) hm (σ t)
  change inverseClockRead (cutImageClock θ) ((e,T),F (σ t))=σ t at h
  rw [F.apply_symm_apply] at h
  simp only [cutSourceTime,h]

/-- Every mapped trace prefix is the exact physical image of its
source trace. This handles both the seed and all finite history cuts. -/
theorem trace_chart_of_order_clock {e y : PlaneRay} (W : ℂ→ℂ) (hW : W 0=0)
    (σ : ℝ ≃o ℝ) {t : ℝ} (hη : ∀ v≤ t,y.η v=W (e.η (σ v))) :
    y.trace t=W '' e.trace (σ t) := by
  ext z
  simp only [PlaneRay.trace,mem_insert_iff,mem_image,mem_Iic]
  constructor
  · rintro (rfl|⟨v,hv,rfl⟩)
    · exact ⟨0,Or.inl rfl,hW⟩
    · exact ⟨e.η (σ v),Or.inr ⟨σ v,σ.monotone hv,rfl⟩,(hη v hv).symm⟩
  · rintro ⟨w,rfl|⟨v,hv,rfl⟩,rfl⟩
    · exact Or.inl hW
    · have hs : σ.symm v≤ t := by rw [←σ.symm_apply_apply t];exact σ.symm.monotone hv
      refine Or.inr ⟨σ.symm v,hs,?_⟩
      rw [hη _ hs,σ.apply_symm_apply]

/-- A stopped physical path transported by the continuous inverse
clock exits at the mapped clock value, and stays frozen thereafter. -/
theorem stopped_chart_of_order_clock {e y : PlaneRay} {B B' : Window} {W : ℂ≃ₜℂ}
    (hB : points B'=W '' points B) (he : e.stoppedAt B)
    (σ : ℝ ≃o ℝ) {t : ℝ} (ht : σ t=e.exitTime B)
    (hη : ∀ v,y.η v=W (e.η (min (e.exitTime B) (σ v))))
    (hy : y.absolute t=y) : y.stoppedAt B' ∧ y.exitTime B'=t := by
  have hmem (v : ℝ) : y.η v∈points B' ↔ e.η (min (e.exitTime B) (σ v))∈points B := by
    rw [hη,hB]
    exact W.injective.mem_set_image
  have hbefore (v : ℝ) (hv : v< t) : y.η v∈points B' := by
    have h := σ.strictMono hv
    rw [ht] at h
    rw [hmem,min_eq_right h.le]
    exact he.2.1 (σ v) h
  have hafter (v : ℝ) (hv : t≤ v) : y.η v∉points B' := by
    have h := σ.monotone hv
    rw [ht] at h
    rw [hmem,min_eq_left h]
    exact he.1
  have hcut : {v | y.η v∉points B'}=Ici t := by
    ext v
    exact ⟨fun hv=>le_of_not_gt fun h=>hv (hbefore v h),hafter v⟩
  have htime : y.exitTime B'=t := by rw [PlaneRay.exitTime,hcut,csInf_Ici]
  exact ⟨by rw [PlaneRay.stoppedAt,htime];exact ⟨hafter t le_rfl,hbefore,by rw [PlaneRay.exitRay,htime];exact hy⟩,htime⟩

end IGBlueprint.Lib.N24_3
