import IGBlueprint.Lib.N5_3FinGlue
import IGBlueprint.Lib.N3_2Subcurve

/-! The glued curve: definition, order of its pieces, and all clauses of pasting. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N4_3Rep N4_5B N6_6Region
open N3_2 (localTime time_bij between_simple heightOf height_cont)

variable {σ : Side} {c : Curve} {p : Pocket}

def diskOf (hp : p.ofChord c) (hs : p.side = σ) : Disks σ c :=
  ⟨p.dom,p,hp,hs,rfl⟩

def Piece (c : Curve) (i : Disks σ c) (z : Curve) : Prop :=
  z.Simple ∧ z.start = c.run (representative i).first ∧
  z.finish = c.run (representative i).last ∧ z.trace ⊆ closure (onSphere i.val)

def pasteRun (hc : Good c) (Y : Disks σ c → Curve) (x : ℝ) : Sph :=
  if h : x ∈ unitInterval ∧ x ∉ contacts σ c then
    let hgap := interval_exists hc h.1 h.2
    let hp := hgap.choose_spec
    (Y (diskOf hp.1 hp.2.1)).run (localTime hgap.choose x)
  else c.run x

variable (hc : Good c) {Y : Disks σ c → Curve}

theorem paste_contact : EqOn (pasteRun hc Y) c.run (contacts σ c) := by
  intro x hx
  exact dite_eq_right (fun h => h.2 hx)

theorem paste_open (hp : p.ofChord c) (hs : p.side = σ) {x : ℝ}
    (hx : x ∈ Ioo p.first p.last) :
    pasteRun hc Y x = (Y (diskOf hp hs)).run (localTime p x) := by
  have h : x ∈ unitInterval ∧ x ∉ contacts σ c :=
    ⟨⟨hp.1.trans hx.1.le,hx.2.le.trans hp.2.2.1⟩,disjoint_left.mp (gap_left hc hp hs) hx⟩
  rw [pasteRun,dite_eq_left h]
  let hgap := interval_exists hc h.1 h.2
  obtain ⟨hq,ht,hy⟩ := hgap.choose_spec
  have hd := dom_of_overlap hc hq ht hp hs hy hx
  obtain ⟨hf,hl⟩ := times_of_dom hc hq hp hd
  change (Y (diskOf hq ht)).run (localTime hgap.choose x) = _
  rw [show diskOf hq ht = diskOf hp hs from Subtype.ext hd,localTime,hf,hl]
  rfl

theorem paste_closed (hY : ∀ i, Piece c i (Y i)) (hp : p.ofChord c) (hs : p.side = σ) :
    EqOn (pasteRun hc Y) ((Y (diskOf hp hs)).run ∘ localTime p) (Icc p.first p.last) := by
  let i := diskOf hp hs
  have h := hY i
  obtain ⟨hf,hl⟩ := times_of_dom hc (rep_info i).1 hp (rep_info i).2.2
  obtain ⟨ht,hu⟩ := left_contacts hp hs
  intro x hx
  rcases hx.1.eq_or_lt with e | e
  · subst x
    rw [paste_contact hc ht,Function.comp_apply,localTime,sub_self,zero_div]
    exact (h.2.1.trans (congrArg c.run hf)).symm
  rcases hx.2.eq_or_lt with f | f
  · subst x
    rw [paste_contact hc hu,Function.comp_apply,localTime,div_self (sub_pos.mpr hp.2.1).ne']
    exact (h.2.2.1.trans (congrArg c.run hl)).symm
  exact paste_open hc hp hs ⟨e,f⟩

variable (hY : ∀ i, Piece c i (Y i))

include hY in
theorem paste_in {p : Pocket} (hp : p.ofChord c) (hs : p.side = σ) :
    MapsTo (pasteRun hc Y) (Icc p.first p.last) (closure (onSphere p.dom)) := by
  intro x hx
  rw [paste_closed hc hY hp hs hx]
  exact (hY (diskOf hp hs)).2.2.2 ⟨_,(time_bij hp).1 hx,rfl⟩

include hY in
theorem paste_cont : ContinuousOn (pasteRun hc Y) unitInterval := by
  refine continuous_pieces hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs
  apply ContinuousOn.congr _ (paste_closed hc hY hp hs)
  exact ((N17_2Window.continuous_run _).comp
    ((continuous_id.sub continuous_const).div_const _)).continuousOn

include hY in
theorem paste_inj : InjOn (pasteRun hc Y) unitInterval := by
  refine pieces_inj hc (paste_contact hc) ?_ (fun _ => paste_in hc hY)
  intro p hp hs x hx y hy e
  rw [paste_closed hc hY hp hs hx,paste_closed hc hY hp hs hy] at e
  have h := time_bij hp
  exact h.2.1 hx hy ((hY (diskOf hp hs)).1 (h.1 hx) (h.1 hy) e)

def pasteRaw : RawCurve :=
  ⟨fun t => pasteRun hc Y t,(paste_cont hc hY).domRestrict⟩

theorem raw_inj : Function.Injective (pasteRaw hc hY) := fun _ _ e =>
  Subtype.ext (paste_inj hc hY (Subtype.property _) (Subtype.property _) e)

def pastedPath := Curve.ofRaw (pasteRaw hc hY)

theorem pasted_simple : (pastedPath hc hY).Simple := simple_ofRaw (raw_inj hc hY)

theorem pasted_trace : (pastedPath hc hY).trace = pasteRun hc Y '' unitInterval := by
  rw [pastedPath,N15_3G1Cut.trace_ofRaw]
  exact Set.ext fun _ => ⟨fun ⟨t,ht⟩ => ⟨t,t.2,ht⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

theorem pasted_first {t : ℝ} (ht : t ∈ unitInterval) :
    (pastedPath hc hY).firstTime {pasteRun hc Y t} = Phi (pasteRaw hc hY) ⟨t,ht⟩ := by
  have hm : pasteRun hc Y t ∈ (pastedPath hc hY).trace :=
    (pasted_trace hc hY).symm ▸ mem_image_of_mem _ ht
  obtain ⟨hu,he⟩ := N17_2Step.firstTime_spec hm
  exact pasted_simple hc hY hu (Phi (pasteRaw hc hY) ⟨t,ht⟩).2
    (he.trans (run_Phi (raw_inj hc hY) ⟨t,ht⟩).symm)

theorem pasted_precedes {s t : ℝ} (hs : s ∈ unitInterval) (ht : t ∈ unitInterval) (hst : s ≤ t) :
    (pastedPath hc hY).precedes (pasteRun hc Y s) (pasteRun hc Y t) := by
  rw [Curve.precedes,pasted_trace,pasted_first hc hY hs,pasted_first hc hY ht]
  exact ⟨mem_image_of_mem _ hs,mem_image_of_mem _ ht,Phi_mono _ (show (⟨s,hs⟩ : unitInterval) ≤ ⟨t,ht⟩ from hst)⟩

include hY in
theorem in_pasted (hp : p.ofChord c) (hs : p.side = σ) :
    (Y (diskOf hp hs)).trace = pasteRun hc Y '' Icc p.first p.last := by
  rw [image_congr (paste_closed hc hY hp hs),image_comp,(time_bij hp).image_eq]
  rfl

theorem ends_pasted (hp : p.ofChord c) (hs : p.side = σ) :
    p.entry = pasteRun hc Y p.first ∧ p.exit = pasteRun hc Y p.last := by
  obtain ⟨ha,hb⟩ := left_contacts hp hs
  rw [paste_contact hc ha,paste_contact hc hb]
  exact hp.2.2.2.2.1.1.2

theorem between_pasted (hp : p.ofChord c) (hs : p.side = σ) :
    (pastedPath hc hY).between p.entry p.exit = Y (diskOf hp hs) := by
  let i := diskOf hp hs
  obtain ⟨ha,hb⟩ := left_contacts hp hs
  obtain ⟨hf,hl⟩ := times_of_dom hc (rep_info i).1 hp (rep_info i).2.2
  have h := hY i
  obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
  have he' : p.entry = (Y i).start := by
    rw [he,paste_contact hc ha,h.2.1,hf]
  have hx' : p.exit = (Y i).finish := by
    rw [hx,paste_contact hc hb,h.2.2.1,hl]
  rw [he',hx']
  apply between_simple (pasted_simple hc hY) h.1
  · rw [in_pasted hc hY hp hs,pasted_trace]
    exact image_mono (Icc_subset_Icc hp.1 hp.2.2.1)
  · rw [← he',← hx',he,hx]
    exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le

theorem pasted_chord : halfChord (pastedPath hc hY) := by
  obtain ⟨ha,hb⟩ := end_contacts hc.2
  have h₀ := run_Phi (raw_inj hc hY) 0
  have h₁ := run_Phi (raw_inj hc hY) 1
  rw [Phi_zero _ (clock_pos (raw_inj hc hY))] at h₀
  rw [Phi_one _ (clock_pos (raw_inj hc hY))] at h₁
  refine ⟨h₀.trans ((paste_contact hc ha).trans hc.2.1),
    h₁.trans ((paste_contact hc hb).trans hc.2.2.1),?_⟩
  rw [pasted_trace]
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ contacts σ c
  · rw [paste_contact hc h]
    exact shore_subset h.2
  obtain ⟨p,hp,hs,hu⟩ := interval_exists hc hx h
  exact closure_mono ((N6_6Region.dom_in hp).trans sdiff_subset)
    (paste_in hc hY hp hs (Ioo_subset_Icc_self hu))

/-- The chord misses the points of a dense set of the ray, off a finite set. -/
def Thin (σ : Side) (F : Set ℝ) (c : Curve) : Prop :=
  ∀ q : ℚ, 0 < (q:ℝ) → σ.sign * (q:ℝ) ∉ F → realPt (σ.sign * q) ∉ c.trace

theorem not_all_contacts {F : Set ℝ} (hF : F.Finite) (hc : Good c) (hm : Thin σ F c) {a b : ℝ}
    (hab : a < b) (hb : b < 1) : ¬ Icc a b ⊆ contacts σ c := by
  intro h
  have hfin {t : ℝ} (ht : t ∈ Icc a b) : ∃ x : ℝ, 0 ≤ σ.sign * x ∧ c.run t = realPt x := by
    rcases shore_cases (h ht).2 with e|e
    · have h1 : c.run 1 = pole := hc.2.2.1
      exact ((ht.2.trans_lt hb).ne (hc.1 (h ht).1 (end_contacts (σ := σ) hc.2).2.1
        (e.trans h1.symm))).elim
    exact e
  obtain ⟨x,hx,ex⟩ := hfin (left_mem_Icc.2 hab.le)
  obtain ⟨y,hy,ey⟩ := hfin (right_mem_Icc.2 hab.le)
  have ho := contact_order hc (h (left_mem_Icc.2 hab.le)) (h (right_mem_Icc.2 hab.le)) hab
  simp only [Function.comp_apply,ex,ey] at ho
  have hsa {r : ℝ} (hr : 0 ≤ r) : |σ.sign * r| = r := by
    rw [abs_mul,abs_of_nonneg hr]; cases σ <;> norm_num [Side.sign]
  have hxy : |x| < |y| := by
    rcases lt_trichotomy |x| |y| with h'|h'|h'
    · exact h'
    · exact (ho.ne (by rw [abs_inj hx hy h'])).elim
    · exact (ho.not_gt (height_abs h')).elim
  have hF' : ((fun r : ℝ => σ.sign * r) ⁻¹' F).Finite := hF.preimage fun r _ s _ e =>
    mul_left_cancel₀ (N6_6Pocket.sign_ne_zero σ) e
  obtain ⟨q,hq,hqF⟩ : ∃ q : ℚ, (q:ℝ) ∈ Ioo |x| |y| ∧ σ.sign * (q:ℝ) ∉ F := by
    have hinf : ((Ioo |x| |y|) \ ((fun r : ℝ => σ.sign * r) ⁻¹' F)).Nonempty :=
      ((Ioo_infinite hxy).sdiff hF').nonempty
    have ho' : IsOpen ((Ioo |x| |y|) \ ((fun r : ℝ => σ.sign * r) ⁻¹' F)) :=
      isOpen_Ioo.sdiff hF'.isClosed
    obtain ⟨_,hz,⟨q,rfl⟩⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_open_nonempty _ ho' hinf
    exact ⟨q,hz.1,hz.2⟩
  have hq0 : 0 < (q:ℝ) := (abs_nonneg x).trans_lt hq.1
  have hqs : 0 < σ.sign * (σ.sign * (q:ℝ)) := by
    rw [← mul_assoc,N6_6.sign_mul_self,one_mul]; exact hq0
  have hqc : realPt (σ.sign * q) ∈ shore σ := subset_closure ⟨_,hqs,rfl⟩
  have hcont : ContinuousOn (heightOf ∘ c.run) (Icc a b) :=
    height_cont.comp (N17_2Window.continuous_run c).continuousOn (fun _ ht => shore_subset (h ht).2)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hcont
    (show heightOf (realPt (σ.sign * q)) ∈ Icc _ _ from by
      simp only [Function.comp_apply,ex,ey]
      exact ⟨(height_abs (by rw [hsa hq0.le]; exact hq.1)).le,
        (height_abs (by rw [hsa hq0.le]; exact hq.2)).le⟩)
  exact hm q hq0 hqF ⟨t,(h ht).1,height_inj (h ht).2 hqc he⟩

theorem gaps_dense {F : Set ℝ} (hF : F.Finite) (hc : Good c) (hm : Thin σ F c) :
    unitInterval ⊆ closure (unitInterval \ contacts σ c) := by
  have key {a b : ℝ} (hab : a < b) (hb : b ≤ 1) : ∃ t ∈ Ioo a b, t ∉ contacts σ c := by
    obtain ⟨s,has,hsb⟩ := exists_between hab
    obtain ⟨u,hsu,hub⟩ := exists_between hsb
    by_contra! h
    exact not_all_contacts hF hc hm hsu (hub.trans_le hb) fun t ht =>
      h t ⟨has.trans_le ht.1,ht.2.trans_lt hub⟩
  intro t ht
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a := max 0 (t-ε)
  let b := min 1 (t+ε)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  obtain ⟨s,hs,hn⟩ := key hab (min_le_left _ _)
  obtain ⟨h0,hlo⟩ := max_lt_iff.mp hs.1
  obtain ⟨h1,hhi⟩ := lt_min_iff.mp hs.2
  exact ⟨s,⟨⟨h0.le,h1.le⟩,hn⟩,by rw [Real.dist_eq,abs_lt];constructor <;> linarith⟩

theorem pasted {F : Set ℝ} (hF : F.Finite) (hm : Thin σ F c) : Pasted c (pastedPath hc hY) σ := by
  refine ⟨pasted_chord hc hY,pasted_simple hc hY,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,hz⟩
    rw [pasted_trace]
    exact ⟨x,hx,paste_contact hc ⟨hx,subset_closure hz⟩⟩
  · intro p hp hs
    refine ⟨?_,?_⟩
    · obtain ⟨he,hx⟩ := ends_pasted (Y := Y) hc hp hs
      obtain ⟨ha,hb⟩ := left_contacts hp hs
      rw [he,hx]
      exact pasted_precedes hc hY ha.1 hb.1 hp.2.1.le
    · rw [between_pasted hc hY hp hs]
      exact (hY (diskOf hp hs)).2.2.2
  · intro p q hp hs hq ht h
    rw [(ends_pasted (Y := Y) hc hp hs).2,(ends_pasted (Y := Y) hc hq ht).1]
    exact pasted_precedes hc hY (left_contacts hp hs).2.1 (left_contacts hq ht).1.1 h
  · rw [pasted_trace]
    rintro _ ⟨x,hx,rfl⟩
    refine closure_mono ?_ (((paste_cont hc hY x hx).mono sdiff_subset).mem_closure_image
      (gaps_dense hF hc hm hx))
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨p,hp,hs,hu⟩ := interval_exists hc ht.1 ht.2
    refine mem_iUnion₂.mpr ⟨p,⟨hp,hs⟩,?_⟩
    rw [between_pasted hc hY hp hs,in_pasted hc hY hp hs]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

end IGBlueprint.Lib.N5_3Fin
