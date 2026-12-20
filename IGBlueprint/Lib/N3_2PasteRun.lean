import IGBlueprint.Lib.N3_2PasteSimple

/-! Insert a curve on each complementary interval, using the time
of the original chord to parametrize the union of all the pieces. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N3_2

variable {c : Curve} {p : Pocket}

def diskOf (hp : p.ofChord c) (hs : p.side = .left) : Disks c :=
  ⟨p.dom,p,hp,hs,rfl⟩

def Piece (c : Curve) (i : Disks c) (z : Curve) : Prop :=
  z.Simple ∧ z.start = c.run (representative i).first ∧
  z.finish = c.run (representative i).last ∧ z.trace ⊆ closure (onSphere i.val)

def localTime (p : Pocket) (x : ℝ) : ℝ := (x - p.first)/(p.last-p.first)

theorem time_bij (hp : p.ofChord c) : BijOn (localTime p) (Icc p.first p.last) unitInterval := by
  have h := sub_pos.mpr hp.2.1
  refine ⟨fun x hx => ⟨div_nonneg (sub_nonneg.mpr hx.1) h.le, ?_⟩, ?_, ?_⟩
  · exact (div_le_one h).mpr (sub_le_sub_right hx.2 _)
  · intro x _ y _ e
    exact sub_left_inj.mp ((div_left_inj' h.ne').mp e)
  · intro t ht
    have h0 : 0 ≤ t := ht.1
    have h1 : t ≤ 1 := ht.2
    refine ⟨p.first+t*(p.last-p.first),⟨le_add_of_nonneg_right (mul_nonneg h0 h.le),
      by linarith [mul_le_of_le_one_left h.le h1]⟩,?_⟩
    rw [localTime,add_sub_cancel_left,mul_div_cancel_right₀ _ h.ne']

def pasteRun (hc : Free c) (Y : Disks c → Curve) (x : ℝ) : Sph :=
  if h : x ∈ unitInterval ∧ x ∉ contacts c then
    let hgap := interval_exists hc h.1 h.2
    let hp := hgap.choose_spec
    (Y (diskOf hp.1 hp.2.1)).run (localTime hgap.choose x)
  else c.run x

variable (hc : Free c) {Y : Disks c → Curve}

theorem paste_contact : EqOn (pasteRun hc Y) c.run (contacts c) := by
  intro x hx
  exact dif_neg (fun h => h.2 hx)

theorem paste_open (hp : p.ofChord c) (hs : p.side = .left) {x : ℝ}
    (hx : x ∈ Ioo p.first p.last) :
    pasteRun hc Y x = (Y (diskOf hp hs)).run (localTime p x) := by
  have h : x ∈ unitInterval ∧ x ∉ contacts c :=
    ⟨⟨hp.1.trans hx.1.le,hx.2.le.trans hp.2.2.1⟩,disjoint_left.mp (gap_left hc hp hs) hx⟩
  rw [pasteRun,dif_pos h]
  let hgap := interval_exists hc h.1 h.2
  obtain ⟨hq,ht,hy⟩ := hgap.choose_spec
  have hd := dom_of_overlap hc hq ht hp hs hy hx
  obtain ⟨hf,hl⟩ := times_of_dom hc hq hp hd
  change (Y (diskOf hq ht)).run (localTime hgap.choose x) = _
  rw [show diskOf hq ht = diskOf hp hs from Subtype.ext hd,localTime,hf,hl]
  rfl

theorem paste_closed (hY : ∀ i, Piece c i (Y i)) (hp : p.ofChord c) (hs : p.side = .left) :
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

end IGBlueprint.Lib.N3_2
