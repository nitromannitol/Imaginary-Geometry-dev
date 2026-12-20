import IGBlueprint.Lib.N21_3CoherentLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

theorem continuous_cut_of_coherent {e : PlaneRay} (hU : Continuous e.U)
    (hX : ∀ t,e.X t∈Icc 0 fullTurn) (hco : ∀ T,e.coherentTo T) : Continuous e.cut := by
  have hcut (s : ℝ) : e.cut s∈Icc 0 fullTurn := by
    unfold PlaneRay.cut
    exact ⟨by linarith [(hX s).2],by linarith [(hX s).1]⟩
  apply continuous_iff_continuousAt.2
  intro t
  have hup (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝 t,e.cut s<e.cut t+η := by
    by_cases ht : e.cut t=fullTurn
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).2]
    have hlt : e.cut t<min (e.cut t+η) fullTurn := lt_min (by linarith) (lt_of_le_of_ne (hcut t).2 ht)
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(hcut t).1.trans_lt hx1,hx2.trans_le (min_le_right _ _)⟩
    let ε := min (x-e.cut t) (e.cut t+η-x)
    have hε : 0<ε := lt_min (sub_pos.2 hx1) (sub_pos.2 (hx2.trans_le (min_le_left _ _)))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hwin] with s hs
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t<g u+e.U u ∧ g u+e.U u<e.cut t+η := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤x-e.cut t := min_le_left _ _
      have h2 : ε≤e.cut t+η-x := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco t s t hst le_rfl _ _ (hold s t hs' ht')).1
      have hh' : e.cut s≤g s+e.U s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').1.le) (hh hh')
      exact hh'.trans_lt (hnear' s hs').2
    · linarith
    · exact ((hco s t s hts le_rfl _ _ (hold t s ht' hs')).2 (hnear' t ht').1).trans (hnear' s hs').2
  have hdown (η : ℝ) (hη : 0 < η) : ∀ᶠ s in 𝓝 t,e.cut t-η<e.cut s := by
    by_cases ht : e.cut t=0
    · exact Eventually.of_forall fun s=>by linarith [(hcut s).1]
    have hlt : max (e.cut t-η) 0<e.cut t := max_lt (by linarith) (lt_of_le_of_ne (hcut t).1 (Ne.symm ht))
    obtain ⟨x,hx1,hx2⟩ := exists_between hlt
    have hx : x∈Ioo 0 fullTurn := ⟨(le_max_right _ _).trans_lt hx1,hx2.trans_le (hcut t).2⟩
    let ε := min (e.cut t-x) (x-(e.cut t-η))
    have hε : 0<ε := lt_min (sub_pos.2 hx2) (sub_pos.2 ((le_max_left _ _).trans_lt hx1))
    obtain ⟨δ,hδ,g,hnear,hpath⟩ := exists_local_old_path hU t x hx hε
    have hwin : Ioo (t-δ) (t+δ)∈𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hwin] with s hs
    have ht' : t∈Icc (t-δ) (t+δ) := ⟨by linarith,by linarith⟩
    have hs' : s∈Icc (t-δ) (t+δ) := ⟨hs.1.le,hs.2.le⟩
    have hnear' (u : ℝ) (hu : u∈Icc (t-δ) (t+δ)) : e.cut t-η<g u+e.U u ∧ g u+e.U u<e.cut t := by
      have hh := abs_lt.1 (hnear u hu)
      have h1 : ε≤e.cut t-x := min_le_left _ _
      have h2 : ε≤x-(e.cut t-η) := min_le_right _ _
      constructor <;> linarith [hh.1,hh.2]
    have hold (a b : ℝ) (ha : a∈Icc (t-δ) (t+δ)) (hb : b∈Icc (t-δ) (t+δ)) :
        e.oldPoint a b (g a+e.U a) (g b+e.U b) := by
      refine ⟨g,rfl,rfl,fun u hu=>?_⟩
      have hsub : Icc a b ⊆ Icc (t-δ) (t+δ) := Icc_subset_Icc ha.1 hb.2
      exact ⟨(hpath u (hsub hu)).1,(hpath u (hsub hu)).2.mono hsub⟩
    rcases lt_trichotomy s t with hst|rfl|hts
    · have hh := (hco t s t hst le_rfl _ _ (hold s t hs' ht')).2
      have hh' : g s+e.U s≤e.cut s := by
        by_contra! hh'
        exact (not_lt_of_ge (hnear' t ht').2.le) (hh hh')
      exact (hnear' s hs').1.trans_le hh'
    · linarith
    · exact (hnear' s hs').1.trans ((hco s t s hts le_rfl _ _ (hold t s ht' hs')).1 (hnear' t ht').2)
  apply Metric.tendsto_nhds.2
  intro η hη
  filter_upwards [hup η hη,hdown η hη] with s hs1 hs2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem continuous_X_of_admissible {e : PlaneRay} (he : e.admissible) : Continuous e.X := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hX (u : ℝ) := ((he.2 u).1.2.2.2 u le_rfl).1
  have hc := continuous_cut_of_coherent hU hX (fun T=>(he.2 T).2)
  have h : e.X = fun t=>fullTurn-e.cut t := by funext t;unfold PlaneRay.cut;ring
  rw [h]
  exact continuous_const.sub hc

end IGBlueprint.Lib.N21_3
