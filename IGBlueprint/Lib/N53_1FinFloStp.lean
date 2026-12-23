import IGBlueprint.Lib.N53_1FinFloDefs

/-!
# Node 53.1: following a path

`Pers`: two curves of the list which run together go on together. `fol_same`, `fol_loc`: two followings which start together agree. `fol_lim`: following up to a
limit time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N62_8Fin (Sample StageGoodD)
open IGBlueprint.Lib.N28_2Fin (Fol)

variable {ι : Type} {K : ℝ} {S : Set Sample} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ} {e : Side}

/-- Two curves of the list which run together for a while go on together. -/
def Pers (K : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) (h : HField) (e : Side) : Prop :=
  ∀ (p p' : Ix q w) (a m : ℝ) (σ : ℝ → ℝ), 0 < a → a < m → m < 1 → ContinuousOn σ (Icc a m) → StrictMonoOn σ (Icc a m) →
    (∀ r ∈ Icc a m, σ r ∈ Ioo (0 : ℝ) 1 ∧ (cds (dual K) (ang e) q w h p').run (σ r) = (cds (dual K) (ang e) q w h p).run r) →
      ∃ m' ∈ Ioo m 1, ∃ τ : ℝ → ℝ, τ m = σ m ∧ ContinuousOn τ (Icc m m') ∧ StrictMonoOn τ (Icc m m') ∧
        ∀ r ∈ Icc m m', τ r ∈ Ioo (0 : ℝ) 1 ∧ (cds (dual K) (ang e) q w h p').run (τ r) = (cds (dual K) (ang e) q w h p).run r

theorem fol_glue' {g y : ℝ → ℂ} {p t r : ℝ} {σ τ : ℝ → ℝ} (h : Fol g y p t σ) (h' : Fol g y t r τ) (e : τ t = σ t) (hpt : p ≤ t) (htr : t ≤ r) :
    ∃ ρ, ρ p = σ p ∧ Fol g y p r ρ := by
  have e1 : EqOn (fun x => if x ≤ t then σ x else τ x) σ (Icc p t) := fun x hx => ite_eq_left hx.2
  have e2 : EqOn (fun x => if x ≤ t then σ x else τ x) τ (Icc t r) := fun x hx => by
    by_cases hxt : x ≤ t
    · have : x = t := le_antisymm hxt hx.1
      subst this; exact (ite_eq_left hxt).trans e.symm
    · exact ite_eq_right hxt
  have hu : Icc p r = Icc p t ∪ Icc t r := (Icc_union_Icc_eq_Icc hpt htr).symm
  refine ⟨fun x => if x ≤ t then σ x else τ x, e1 ⟨le_rfl, hpt⟩, ?_, ?_, fun x hx => ?_⟩
  · rw [hu]; exact (h.cont.congr e1).union_of_isClosed (h'.cont.congr e2) isClosed_Icc isClosed_Icc
  · rw [hu]; exact (h.mono.congr e1.symm).union (h'.mono.congr e2.symm) (isGreatest_Icc hpt) (isLeast_Icc htr)
  · rcases le_total x t with hxt | hxt
    · rw [show (if x ≤ t then σ x else τ x) = σ x from e1 ⟨hx.1, hxt⟩]; exact h.pos x ⟨hx.1, hxt⟩
    · rw [show (if x ≤ t then σ x else τ x) = τ x from e2 ⟨hxt, hx.2⟩]; exact h'.pos x ⟨hxt, hx.2⟩

/-- Two followings of an injective path which start together agree. -/
theorem fol_same {g y : ℝ → ℂ} {p T : ℝ} {σ τ : ℝ → ℝ} (h : Fol g y p T σ) (h' : Fol g y p T τ) (hi : InjOn g (Icc p T)) (e : σ p = τ p) : EqOn σ τ (Icc p T) := by
  have key : ∀ {σ τ : ℝ → ℝ}, Fol g y p T σ → Fol g y p T τ → σ p = τ p → σ T ≤ τ T → EqOn σ τ (Icc p T) := by
    intro σ τ h h' e hle t ht
    have hpT := ht.1.trans ht.2
    have h1 : σ t ∈ Icc (τ p) (τ T) := ⟨e ▸ (h.maps ht).1, (h.maps ht).2.trans hle⟩
    obtain ⟨t', ht', e1⟩ := intermediate_value_Icc hpT h'.cont h1
    have h2 : g t = g t' := by rw [← h.pos t ht, ← h'.pos t' ht', e1]
    rw [← e1, hi ht ht' h2]
  rcases le_total (σ T) (τ T) with hle | hle
  · exact key h h' e hle
  · exact (key h' h e.symm hle).symm

/-- Two followings of a locally injective path which start together agree. -/
theorem fol_loc {g y : ℝ → ℂ} {p T : ℝ} {σ τ : ℝ → ℝ} (h : Fol g y p T σ) (h' : Fol g y p T τ) (hi : ∀ t ∈ Ico p T, ∃ d > t, InjOn g (Icc t d))
    (e : σ p = τ p) : EqOn σ τ (Icc p T) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc p T) := by
    have h1 : IsClosed {r : Icc p T | σ r = τ r} :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.1 h.cont) (continuousOn_iff_continuous_domRestrict.1 h'.cont)
    have h2 := (isClosed_Icc (a := p) (b := T)).isClosedMap_subtype_val _ h1
    convert h2 using 1
    ext r; constructor
    · rintro ⟨a, b⟩; exact ⟨⟨r, b⟩, a, rfl⟩
    · rintro ⟨⟨r, b⟩, a, rfl⟩; exact ⟨a, b⟩
  refine fun r hr => (hcl.Icc_subset_of_forall_exists_gt e (fun x hx y hy => ?_)) hr
  obtain ⟨d, hd, hinj⟩ := hi x hx.2
  set m := min (min d y) T with hm
  have h1 : x < m := lt_min (lt_min hd hy) hx.2.2
  have h2 : m ≤ T := min_le_right _ _
  have h3 := fol_same (h.mono' hx.2.1 h2) (h'.mono' hx.2.1 h2) (hinj.mono (Icc_subset_Icc_right ((min_le_left _ _).trans (min_le_left _ _)))) hx.1
  exact ⟨m, h3 ⟨h1.le, le_rfl⟩, h1, (min_le_left _ _).trans (min_le_right _ _)⟩

/-- **Following up to a limit time**, when the times stay in a bounded interval. -/
theorem fol_lim {g y : ℝ → ℂ} {p t₀ T T' : ℝ} {κ₀ : ℝ → ℝ} (h0 : p < t₀) (hT : t₀ < T) (hy : ContinuousOn y (Icc (κ₀ p) T')) (hg : ContinuousOn g (Icc p T))
    (hi : ∀ t ∈ Ico t₀ T, ∃ d > t, InjOn g (Icc t d)) (h : ∀ t ∈ Ioo t₀ T, ∃ κ, EqOn κ κ₀ (Icc p t₀) ∧ κ t ≤ T' ∧ Fol g y p t κ) :
    ∃ κ, EqOn κ κ₀ (Icc p t₀) ∧ κ T ≤ T' ∧ Fol g y p T κ := by
  choose! κ hκ0 hκT hκ using h
  set ρ : ℝ → ℝ := fun r => κ ((max r t₀ + T) / 2) r with hρ
  have mid : ∀ {r}, r < T → (max r t₀ + T) / 2 ∈ Ioo t₀ T ∧ r < (max r t₀ + T) / 2 := fun {r} hr => by
    have h1 := le_max_left r t₀; have h2 := le_max_right r t₀; have h3 := max_lt hr hT
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have agree : ∀ {t t'}, t ∈ Ioo t₀ T → t' ∈ Ioo t₀ T → t ≤ t' → EqOn (κ t) (κ t') (Icc p t) := fun {t t'} ht ht' htt r hr => by
    rcases le_total r t₀ with h1 | h1
    · rw [hκ0 t ht ⟨hr.1, h1⟩, hκ0 t' ht' ⟨hr.1, h1⟩]
    · exact fol_loc ((hκ _ ht).mono' h0.le le_rfl) ((hκ _ ht').mono' h0.le htt) (fun s hs => hi s ⟨hs.1, hs.2.trans ht.2⟩)
        ((hκ0 t ht ⟨h0.le, le_rfl⟩).trans (hκ0 t' ht' ⟨h0.le, le_rfl⟩).symm) ⟨h1, hr.2⟩
  have eρ : ∀ {t}, t ∈ Ioo t₀ T → EqOn ρ (κ t) (Icc p t) := fun {t} ht r hr => by
    have hr' := mid (hr.2.trans_lt ht.2)
    rcases le_total ((max r t₀ + T) / 2) t with h1 | h1
    · exact agree hr'.1 ht h1 ⟨hr.1, hr'.2.le⟩
    · exact (agree ht hr'.1 h1 hr).symm
  have fρ : ∀ {t}, t ∈ Ioo t₀ T → Fol g y p t ρ := fun {t} ht =>
    ⟨(hκ t ht).cont.congr (eρ ht), (hκ t ht).mono.congr (eρ ht).symm, fun r hr => by rw [eρ ht hr]; exact (hκ t ht).pos r hr⟩
  have e0 : EqOn ρ κ₀ (Icc p t₀) := fun r hr => by
    have hm := (mid hT).1
    rw [eρ hm ⟨hr.1, hr.2.trans hm.1.le⟩, hκ0 _ hm hr]
  have hpT : p < T := h0.trans hT
  have mono : StrictMonoOn ρ (Ico p T) := fun a ha b hb hab => by
    have hm := mid hb.2
    exact (fρ hm.1).mono ⟨ha.1, (hab.trans hm.2).le⟩ ⟨hb.1, hm.2.le⟩ hab
  have pos : ∀ r ∈ Ico p T, y (ρ r) = g r := fun r hr => (fρ (mid hr.2).1).pos r ⟨hr.1, (mid hr.2).2.le⟩
  have hlo : ∀ r ∈ Ico p T, κ₀ p ≤ ρ r := fun r hr => by
    rw [← e0 ⟨le_rfl, h0.le⟩]; exact mono.monotoneOn ⟨le_rfl, hpT⟩ hr hr.1
  have hup : ∀ r ∈ Ico p T, ρ r ≤ T' := fun r hr => by
    have hm := mid hr.2
    refine ((fρ hm.1).mono.monotoneOn ⟨hr.1, hm.2.le⟩ ⟨hr.1.trans hm.2.le, le_rfl⟩ hm.2.le).trans ?_
    rw [eρ hm.1 ⟨hr.1.trans hm.2.le, le_rfl⟩]; exact hκT _ hm.1
  have lim : Tendsto (fun r => y (ρ r)) (𝓝[<] T) (𝓝 (g T)) := by
    refine (((hg T ⟨hpT.le, le_rfl⟩).mono Ico_subset_Icc_self).tendsto.mono_left ?_).congr' ?_
    · exact nhdsWithin_le_iff.2 (Ico_mem_nhdsLT hpT)
    · filter_upwards [Ico_mem_nhdsLT hpT] with r hr using (pos r hr).symm
  have mon' : MonotoneOn ρ (Ico p T) := mono.monotoneOn
  have hb : BddAbove (ρ '' Ico p T) := ⟨T', by rintro _ ⟨r, hr, rfl⟩; exact hup r hr⟩
  set L := sSup (ρ '' Ico p T) with hL
  have hlt : ∀ r ∈ Ico p T, ρ r < L := fun r hr => by
    have hm := mid hr.2
    have hm' : (max r t₀ + T) / 2 ∈ Ico p T := ⟨hr.1.trans hm.2.le, hm.1.2⟩
    exact (mono hr hm' hm.2).trans_le (le_csSup hb ⟨_, hm', rfl⟩)
  have hLT : L ≤ T' := csSup_le ⟨_, p, ⟨le_rfl, hpT⟩, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hup r hr)
  have hLI : L ∈ Icc (κ₀ p) T' := ⟨(hlo p ⟨le_rfl, hpT⟩).trans (hlt p ⟨le_rfl, hpT⟩).le, hLT⟩
  have hlim : Tendsto ρ (𝓝[<] T) (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (show (ρ '' Ico p T).Nonempty from ⟨_, ⟨p, ⟨le_rfl, hpT⟩, rfl⟩⟩) ha
      filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
      exact h1.trans_le (mon' hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.le)
    · filter_upwards [Ico_mem_nhdsLT hpT] with s hs using (hlt s hs).trans ha
  have hyL : y L = g T := by
    refine tendsto_nhds_unique (((hy L hLI).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)) lim
    filter_upwards [Ico_mem_nhdsLT hpT] with s hs using ⟨hlo s hs, hup s hs⟩
  refine ⟨Function.update ρ T L, fun r hr => by rw [Function.update_of_ne (hr.2.trans_lt hT).ne, e0 hr], by rw [Function.update_self]; exact hLT, ?_, ?_,
    fun r hr => ?_⟩
  · intro r hr
    rcases hr.2.lt_or_eq with h1 | h1
    · have hm := mid h1
      have h2 := (fρ hm.1).cont r ⟨hr.1, hm.2.le⟩
      have h3 : ContinuousWithinAt ρ (Icc p T) r := h2.mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Iio ((max r t₀ + T) / 2), isOpen_Iio, hm.2, fun s hs => ⟨hs.2.1, hs.1.le⟩⟩)
      refine h3.congr_of_eventuallyEq ?_ (Function.update_of_ne h1.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with s hs using Function.update_of_ne (ne_of_lt hs) _ _
    · subst h1
      rw [continuousWithinAt_update_same]
      exact hlim.mono_left (nhdsWithin_mono _ fun s hs => lt_of_le_of_ne hs.1.2 hs.2)
  · intro a ha b hb' hab
    have ha' : a ∈ Ico p T := ⟨ha.1, hab.trans_le hb'.2⟩
    rw [Function.update_of_ne ha'.2.ne]
    rcases hb'.2.lt_or_eq with h1 | h1
    · rw [Function.update_of_ne h1.ne]; exact mono ha' ⟨hb'.1, h1⟩ hab
    · rw [h1, Function.update_self]; exact hlt a ha'
  · rcases hr.2.lt_or_eq with h1 | h1
    · rw [Function.update_of_ne h1.ne]; exact pos r ⟨hr.1, h1⟩
    · rw [h1, Function.update_self]; exact hyL

end IGBlueprint.Lib.N53_1Fin
