import IGBlueprint.Lib.N11_4RnoDefs
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N11_1FinGeo
import IGBlueprint.Lib.N11_1RepOne

/-! # Node 11.4, `NearOrd`: the times at which two records which match visit the points of the window

`Visit c a T f κ`: the curve `c` is the image under `f` of the path of the stage `a` up to the time `T`, on the clock `κ`.
`visit_match`: if two such curves match in order in `Z`, points of the two paths in the open half-plane correspond, in the order of the time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo
open IGBlueprint.Lib.N11_1Rep (upS upS_spec)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)

local notation "I" => unitInterval

/-- A boundary point of the half-plane is not sent into the region. -/
theorem bd_region {d : ChordData} (h : d.good) {u : Sph} (hu : u ∈ closure half) (hf : d.f u ∈ d.region) : u ∈ half := by
  rw [← pt_dm h] at hf
  obtain ⟨p, hp, e⟩ := hf
  have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
  have h1 : Tendsto d.f (𝓝[half] u) (𝓝 (pt p)) := e ▸ (h.2.1.2 u hu).mono subset_closure
  have h2 : Tendsto (fun x => value (d.f x)) (𝓝[half] u) (𝓝 p) :=
    (N4_5.continuousAt_value (OnePoint.coe_ne_infty p)).tendsto.comp h1
  have h3 : ContinuousAt (nc d) p := ((nc_cht h).diff.differentiableAt ((dm_open h).mem_nhds hp)).continuousAt
  have h4 : Tendsto (fun x => pt (nc d (value (d.f x)))) (𝓝[half] u) (𝓝 (pt (nc d p))) :=
    pt_open.continuous.continuousAt.tendsto.comp (h3.tendsto.comp h2)
  have h5 : Tendsto (fun x : Sph => x) (𝓝[half] u) (𝓝 (pt (nc d p))) := by
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [(fc_pt h hz).1, value_pt, nc_fc h hz]
  rw [tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h5]
  exact mem_image_of_mem _ (nc_mem hp)

/-- The curve `c` runs through the points `f (a.η s)`, `s ≤ T`, at the times `κ s`. -/
structure Visit (c : Curve) (a : Stage) (T : ℝ≥0∞) (f : SphereMap) (κ : ℝ≥0 → ℝ) : Prop where
  mono : ∀ s t : ℝ≥0, s ≤ t → κ s ≤ κ t
  mem : ∀ s, κ s ∈ I
  run : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ T → c.run (κ s) = f (pt (a.η s))
  surj : ∀ u ∈ I, (∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ T ∧ c.run u = f (pt (a.η s)) ∧ (κ s = u ∨ (s : ℝ≥0∞) = T ∧ κ s ≤ u)) ∨
    c.run u = f pole

theorem exists_visit {w : Word} {a : Stage} {T : ℝ≥0∞} (h : Fine w a) (hT : T ≤ a.life) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) (hc : (cutE a T).trace ⊆ closure half) : ∃ κ, Visit ((cutE a T).map f) a T f κ := by
  obtain ⟨h1, h2, h3, h4⟩ := upS_spec h hT
  obtain ⟨α, hα⟩ := N62_7Fin.exists_clocked (N4_3Start.fromTime_continuousOn h1.gen)
  have e1 : Curve.ofFun (upS a T).fromTime = cutE a T := h2
  have hrun : ContinuousOn (f ∘ (cutE a T).run) (Icc 0 1) := hf.comp (N1_2.continuousOn_run _) fun u hu => hc (mem_image_of_mem _ hu)
  obtain ⟨β, hβ⟩ := N62_7Fin.exists_clocked hrun
  have e2 : Curve.ofFun (f ∘ (cutE a T).run) = (cutE a T).map f := rfl
  have hτ : ∀ s : ℝ≥0, (s : ℝ) / (1 + s) ∈ I ∧ (s : ℝ) / (1 + s) < 1 := fun s => by
    have h5 : (0 : ℝ) < 1 + s := by positivity
    exact ⟨⟨by positivity, (div_le_one h5).2 (by linarith)⟩, (div_lt_one h5).2 (by linarith)⟩
  have hfr : ∀ s : ℝ≥0, (upS a T).fromTime ((s : ℝ) / (1 + s)) = pt ((upS a T).η s) := fun s => by
    have h7 : (s : ℝ) / (1 + s) / (1 - (s : ℝ) / (1 + s)) = s := by
      have h5 : (1 : ℝ) + s ≠ 0 := by positivity
      field_simp; ring
    unfold Stage.fromTime
    rw [ite_eq_left (hτ s).2, h7, Real.toNNReal_coe]
  have hmτ : ∀ s t : ℝ≥0, s ≤ t → (s : ℝ) / (1 + s) ≤ (t : ℝ) / (1 + t) := fun s t hst => by
    have h5 : (s : ℝ) ≤ t := hst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine ⟨fun s => β (α ((s : ℝ) / (1 + s))), fun s t hst => ?_, fun s => ?_, fun s hs => ?_, fun u hu => ?_⟩
  · exact hβ.mono (hα.maps (hτ s).1) (hα.maps (hτ t).1) (hα.mono (hτ s).1 (hτ t).1 (hmτ s t hst))
  · exact hβ.maps (hα.maps (hτ s).1)
  · rw [← e2, hβ.run _ (hα.maps (hτ s).1), Function.comp_apply, ← e1, hα.run _ (hτ s).1, hfr, (h4 s hs).1]
  · obtain ⟨v, hv, rfl⟩ := hβ.surj hu
    obtain ⟨r, hr, rfl⟩ := hα.surj hv
    have hru : ((cutE a T).map f).run (β (α r)) = f ((upS a T).fromTime r) := by
      rw [← e2, hβ.run _ hv, Function.comp_apply, ← e1, hα.run _ hr]
    -- a pause at the end
    have hend : ∀ hT' : T ≠ ⊤, (upS a T).fromTime r = pt (a.η T.toNNReal) → (T.toNNReal : ℝ) / (1 + T.toNNReal) ≤ r →
        ∃ s : ℝ≥0, (s : ℝ≥0∞) ≤ T ∧ ((cutE a T).map f).run (β (α r)) = f (pt (a.η s)) ∧
          (β (α ((s : ℝ) / (1 + s))) = β (α r) ∨ (s : ℝ≥0∞) = T ∧ β (α ((s : ℝ) / (1 + s))) ≤ β (α r)) := fun hT' h5 h6 =>
      ⟨T.toNNReal, ENNReal.coe_toNNReal_le_self, by rw [hru, h5], Or.inr ⟨ENNReal.coe_toNNReal hT',
        hβ.mono (hα.maps (hτ _).1) (hα.maps hr) (hα.mono (hτ _).1 hr h6)⟩⟩
    rcases eq_or_lt_of_le hr.2 with rfl | hr1
    · by_cases hT' : T = ⊤
      · right
        rw [hru]
        unfold Stage.fromTime Stage.endPoint
        rw [ite_eq_right (lt_irrefl _), ite_eq_left (h3.trans hT')]
      · left
        refine hend hT' ?_ (hτ _).2.le
        unfold Stage.fromTime Stage.endPoint
        rw [ite_eq_right (lt_irrefl _), ite_eq_right (by rwa [h3]), h3, (h4 _ ENNReal.coe_toNNReal_le_self).1]
    · left
      have hr2 : 0 < 1 - r := by linarith
      set s : ℝ≥0 := (r / (1 - r)).toNNReal with hs
      have hsr : (s : ℝ) = r / (1 - r) := Real.coe_toNNReal _ (div_nonneg hr.1 hr2.le)
      have hrs : (s : ℝ) / (1 + s) = r := by rw [hsr]; field_simp; ring
      rcases le_total (s : ℝ≥0∞) T with h5 | h5
      · refine ⟨s, h5, ?_, Or.inl (by simp only [hrs])⟩
        rw [hru, ← hrs, hfr, (h4 s h5).1]
      · have h6 : T ≠ ⊤ := (h5.trans_lt ENNReal.coe_lt_top).ne
        refine hend h6 ?_ ?_
        · rw [← hrs, hfr, h1.gen.2.2.1 _ (h3.le.trans h5), h3, (h4 _ ENNReal.coe_toNNReal_le_self).1]
        · rw [← hrs]
          exact hmτ _ _ (ENNReal.toNNReal_mono ENNReal.coe_ne_top h5)

/-- What the match needs of the two charts: their regions are equal in `Z`. -/
theorem exists_partner {d d' : ChordData} (h' : d'.good) {Z : Region} (hr : d.region ∩ Z = d'.region ∩ Z)
    {c c' : Curve} {a a' : Stage} {T T' : ℝ≥0∞} {κ κ' : ℝ≥0 → ℝ} (V : Visit c a T d.f κ) (V' : Visit c' a' T' d'.f κ')
    (hη' : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ T' → pt (a'.η t) ∈ closure half) (hp : pole ∈ closure half)
    {u : I ≃o I} (hu : ∀ t : I, c.rep t ∈ Z ∨ c'.rep (u t) ∈ Z → c.rep t = c'.rep (u t)) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ T)
    {g : ℂ} (hg : a.η s = g) (hgH : g ∈ H) (hgZ : d.f (pt g) ∈ Z) :
    ∃ s' : ℝ≥0, (s' : ℝ≥0∞) ≤ T' ∧ a'.η s' ∈ H ∧ d'.f (pt (a'.η s')) = d.f (pt g) ∧
      (κ' s' = u ⟨κ s, V.mem s⟩ ∨ (s' : ℝ≥0∞) = T' ∧ κ' s' ≤ u ⟨κ s, V.mem s⟩) := by
  set t : I := ⟨κ s, V.mem s⟩ with ht
  have e1 : c.rep t = d.f (pt g) := by
    rw [← N17_2Chart.run_coe, ← hg]; exact V.run s hs
  have e2 : c'.run (u t) = d.f (pt g) := by
    rw [N17_2Chart.run_coe, ← hu t (Or.inl (by rw [e1]; exact hgZ)), e1]
  have h1 : d.f (pt g) ∈ d'.region := (hr.subset ⟨mem_image_of_mem _ (mem_image_of_mem _ hgH), hgZ⟩).1
  rcases V'.surj (u t) (u t).2 with ⟨s', h2, h3, h4⟩ | h2
  · have h5 : d'.f (pt (a'.η s')) = d.f (pt g) := h3.symm.trans e2
    have h6 := bd_region h' (hη' s' h2) (h5 ▸ h1)
    obtain ⟨z, hz, e⟩ := h6
    exact ⟨s', h2, by rw [← pt_inj e]; exact hz, h5, h4⟩
  · exfalso
    have h6 := bd_region h' hp (by rw [← h2, e2]; exact h1)
    exact half_ne h6 rfl

/-- **The order of the visits.** -/
theorem partner_order {d d' : ChordData} {c c' : Curve} {a a' : Stage} {T T' : ℝ≥0∞} {κ κ' : ℝ≥0 → ℝ} (V : Visit c a T d.f κ)
    (V' : Visit c' a' T' d'.f κ') {u : I ≃o I} {s₁ s₂ s₁' s₂' : ℝ≥0} (h1 : (s₁ : ℝ≥0∞) ≤ T) (h2 : (s₂ : ℝ≥0∞) ≤ T) (h1' : (s₁' : ℝ≥0∞) ≤ T')
    (_h2' : (s₂' : ℝ≥0∞) ≤ T')
    (k1 : κ' s₁' = u ⟨κ s₁, V.mem s₁⟩ ∨ (s₁' : ℝ≥0∞) = T' ∧ κ' s₁' ≤ u ⟨κ s₁, V.mem s₁⟩)
    (k2 : κ' s₂' = u ⟨κ s₂, V.mem s₂⟩ ∨ (s₂' : ℝ≥0∞) = T' ∧ κ' s₂' ≤ u ⟨κ s₂, V.mem s₂⟩)
    (e1 : d'.f (pt (a'.η s₁')) = d.f (pt (a.η s₁))) (e2 : d'.f (pt (a'.η s₂')) = d.f (pt (a.η s₂)))
    (hne : d.f (pt (a.η s₁)) ≠ d.f (pt (a.η s₂))) (h : s₁ < s₂) : s₁' < s₂' := by
  have hne' : s₁' ≠ s₂' := fun e => hne (by rw [← e1, ← e2, e])
  have hk : κ s₁ < κ s₂ := lt_of_le_of_ne (V.mono _ _ h.le) fun e => hne (by rw [← V.run s₁ h1, ← V.run s₂ h2, e])
  have hu : ((u ⟨κ s₁, V.mem s₁⟩ : I) : ℝ) < u ⟨κ s₂, V.mem s₂⟩ := u.strictMono (Subtype.mk_lt_mk.2 hk)
  by_contra hn
  have hlt : s₂' < s₁' := lt_of_le_of_ne (not_lt.1 hn) hne'.symm
  have h3 := V'.mono _ _ hlt.le
  have h4 : κ' s₂' = u ⟨κ s₂, V.mem s₂⟩ := k2.resolve_right fun h5 => by
    exact absurd (ENNReal.coe_lt_coe.2 hlt) (not_lt.2 (h1'.trans h5.1.ge))
  have h5 : κ' s₁' ≤ u ⟨κ s₁, V.mem s₁⟩ := by
    rcases k1 with h | h
    · exact h.le
    · exact h.2
  linarith

end IGBlueprint.Lib.N11_4Rno
