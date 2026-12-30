-- First study. Excludes source transcription and narrative commentary.
/- This study uses only Lean 3 core. No axioms introduced.
   Questions come from an interpretation. All theorems are conditional on that choice. -/
namespace Tension
universes u v w
variables {X : Type u} {O : Type v} {Y : Type w}

def Reads (e : X → O) (q : X → Prop) : Prop :=
  ∃ d : O → Prop, ∀ x, d (e x) ↔ q x
def Stable (e : X → O) (q : X → Prop) : Prop :=
  ∀ x y, e x = e y → (q x ↔ q y)
def Clash (e : X → O) (q : X → Prop) : Prop :=
  ∃ x y, e x = e y ∧ q x ∧ ¬ q y
def Finer (fine : X → Y) (coarse : X → O) : Prop :=
  ∀ x y, fine x = fine y → coarse x = coarse y

theorem descent (e : X → O) (q : X → Prop) : Reads e q ↔ Stable e q :=
begin
 split,
 { intro R, cases R with d h, intros x y k, apply (h x).symm.trans, rw [k], exact h y },
 { intro h, refine ⟨λ o, ∃ x, e x=o ∧ q x, _⟩,
   intro y, split,
   { exact λ a, exists.elim a (λ x hx,(h x y hx.1).mp hx.2) },
   { exact λ a, ⟨y,rfl,a⟩ } }
end
theorem obstruction {e : X → O} {q : X → Prop} (h : Clash e q) : ¬ Reads e q :=
λ r, exists.elim h (λ a ha,exists.elim ha (λ b hb,hb.2.2 (((descent e q).mp r a b hb.1).mp hb.2.1)))
theorem complete (e : X → O) (q : X → Prop) : ¬ Clash e q → Reads e q :=
begin
 intro h, apply (descent e q).mpr, intros a b he,
 exact ⟨λ qa, classical.by_contradiction (λ nb,h ⟨a,b,he,qa,nb⟩),
        λ qb, classical.by_contradiction (λ na,h ⟨b,a,he.symm,qb,na⟩)⟩
end
theorem monotone {e : X → O} {f : X → Y} (h : Finer f e)
 {q : X → Prop} (r : Reads e q) : Reads f q :=
(descent f q).mpr (λ x y eq,(descent e q).mp r x y (h x y eq))

def preserve {I : Type} (e : X → O) (q : I → X → Prop) (x y : X) :=
  e x=e y ∧ ∀ i,q i x ↔ q i y
theorem minimal {I : Type} (e : X → O) (q : I → X → Prop) (f : X → Y) :
 (Finer f e ∧ ∀ i, Reads f (q i)) ↔ (∀ x y, f x=f y → preserve e q x y) :=
begin
 split,
 { exact λ h x y a,⟨h.1 x y a,λ i,(descent f (q i)).mp (h.2 i) x y a⟩ },
 { exact λ h,⟨λ x y a,(h x y a).1,λ i,(descent f (q i)).mpr (λ x y a,(h x y a).2 i)⟩ }
end

inductive negcase | rose | lion | spirit
open negcase
def polarity : negcase → bool := λ _, ff
inductive sortname | colour | animal | furniture | mental
open sortname

def slots : negcase → sortname × sortname
| rose := (colour,colour)
| lion := (animal,furniture)
| spirit := (mental,animal)
def live : negcase → Prop
| rose := true
| lion := false
| spirit := false
theorem polarity_loss : Clash polarity live := ⟨rose,lion,rfl,trivial,id⟩
theorem no_polarity_test : ¬ Reads polarity live := obstruction polarity_loss
theorem preserving_yes : Reads polarity (λ x,polarity x=ff) := ⟨λ b,b=ff,λ x,iff.rfl⟩

theorem aligned_cases : Reads slots live :=
⟨λ p,p.1=p.2, by { intro x, cases x, exact ⟨λ _,trivial,λ _,rfl⟩,
  exact ⟨λ h,sortname.no_confusion h,λ h,false.elim h⟩,
  exact ⟨λ h,sortname.no_confusion h,λ h,false.elim h⟩ }⟩

def alternative (z : bool × bool × bool) : Prop := z.2.1=tt ∨ z.2.2=tt
def redOnly (z : bool × bool × bool) := z.1
def palette (z : bool × bool × bool) := (z.1, z.1 || z.2.1 || z.2.2)
theorem lost_alternative : Clash redOnly alternative :=
 ⟨(ff,tt,ff),(ff,ff,ff),rfl,or.inl rfl,λ h,or.elim h (λ e,bool.no_confusion e) (λ e,bool.no_confusion e)⟩

def nonred (q : bool × bool) : bool × bool × bool := (ff,q)
theorem recovered : Reads (λ x,palette (nonred x)) (λ x,alternative (nonred x)) :=
begin
 refine ⟨λ p,p.2=tt, _⟩,
 intro x, cases x with y w, cases y; cases w;
 unfold palette alternative nonred; exact dec_trivial
end

theorem bicolour : Clash palette alternative :=
 ⟨(tt,tt,ff),(tt,ff,ff),rfl,or.inl rfl,λ h,or.elim h (λ e,bool.no_confusion e) (λ e,bool.no_confusion e)⟩
theorem not_which : Clash (λ x,palette (nonred x)) (λ x,x.1=tt) :=
 ⟨(tt,ff),(ff,tt),rfl,rfl,λ h,bool.no_confusion h⟩

def facts (_ : bool → bool → Prop) := (ff,ff)
def bothWays (r : bool → bool → Prop) := r ff tt ∧ r tt ff
def motion (r : bool → bool → Prop) := (r ff tt,r tt ff)
theorem static_loss : Clash facts bothWays :=
 ⟨λ x y,x≠y,λ _ _,false,rfl,⟨dec_trivial,dec_trivial⟩,λ a,a.1⟩
theorem enriched : Reads motion bothWays := ⟨λ p,p.1 ∧ p.2,λ x,iff.rfl⟩
theorem arrow_missing : Clash (λ r : bool → bool → Prop,r ff tt) bothWays :=
 ⟨λ _ _,true,λ x _,cond x false true,rfl,⟨trivial,trivial⟩,λ a,a.2⟩

def report (a : ℕ) (P : ℕ → bool) (i : ℕ) := if i=a then ff else P i
theorem outside (a : ℕ) : Clash (report a) (λ P,P a=tt) :=
begin
 refine ⟨λ i, if i=a then tt else ff, λ _,ff,_,_,λ h,bool.no_confusion h⟩,
 { funext i, unfold report, by_cases i=a; simp [h] },
 { simp }
end

def update (x : bool × bool) := (x.2,x.1)
theorem update_failure : ¬ ∃ f : bool → bool, ∀ x : bool × bool, f x.1 = (update x).1 :=
λ h, exists.elim h (λ f a,bool.no_confusion ((a (ff,ff)).symm.trans (a (ff,tt))))

theorem echo (e : X → O) (q : X → Prop) (n : ℕ) :
 Reads (λ x,λ i : fin (n+1),e x) q ↔ Reads e q :=
begin
 split,
 { apply monotone, intros x y h, funext i, exact h },
 { apply monotone, intros x y h, have eq := congr_fun h (⟨0,nat.zero_lt_succ n⟩ : fin (n+1)), exact eq }
end

theorem injective_suffices {e : X → O} (h : function.injective e) (q : X → Prop) :
 Reads e q := (descent e q).mpr (λ x y he,by {rw [h he]})
end Tension

/- Dynamic adequacy. F is an externally specified step to be tested, never inferred for free. -/
namespace Process
open Tension
universes u v
variables {X : Type u} {O : Type v}
def respects (e : X → O) (F : X → X) :=
 ∀ x y, e x=e y → e (F x)=e (F y)
def run (F : X → X) : ℕ → X → X
| 0 := id
| (n+1) := λ x,F (run n x)
theorem every_step (e : X → O) (F : X → X) :
 respects e F ↔ (∀ n x y, e x=e y → e (run F n x) = e (run F n y)) :=
begin
 split,
 { intros h n x y k, induction n with n ih,
   {exact k}, {exact h _ _ ih} },
 { exact λ h, h 1 }
end

theorem next_question (e : X → O) (F : X → X) :
 respects e F ↔ ∀ q : X → Prop, Reads e q → Reads e (λ x,q (F x)) :=
begin
 split,
 { intros h q t, apply (descent _ _).mpr, intros x y k,
   exact (descent e q).mp t (F x) (F y) (h x y k) },
 { intros h x y k,
   have q : Reads e (λ z,e z=e (F y)) := ⟨λ w,w=e (F y),λ z,iff.rfl⟩,
   exact ((descent _ _).mp (h _ q) x y k).mpr rfl }
end

def history (e : X → O) (F : X → X) (x y : X) :=
 ∀ n,e (run F n x) = e (run F n y)
theorem forward (F : X → X) (n : ℕ) (x : X) : run F n (F x)=run F (n+1) x :=
begin induction n with n ih, refl, exact congr_arg F ih end
theorem stable_history (e : X → O) (F : X → X) (x y : X)
 (h : history e F x y) : e x=e y ∧ history e F (F x) (F y) :=
⟨h 0, λ n, by {rw [forward,forward],exact h (n+1)}⟩
theorem maximal (e : X → O) (F : X → X) (R : X → X → Prop)
 (invariant : ∀ x y,R x y → R (F x) (F y)) (separates : ∀ x y,R x y → e x=e y) :
 ∀ x y,R x y → history e F x y :=
begin
 intros x y h n, apply separates, induction n with n ih,
 { exact h }, { exact invariant _ _ ih }
end

theorem later_loss : ¬ respects (λ x : bool × bool,x.1) update :=
λ h,bool.no_confusion (h (ff,ff) (ff,tt) rfl)
theorem two_slots (x y : bool × bool) :
 history (λ z : bool × bool,z.1) update x y ↔ x=y :=
begin
 split,
 { intro h, cases x with a b, cases y with c d,
   have u : a=c := h 0, have v : b=d := h 1, rw [u,v] },
 { intro h, cases h, exact λ _,rfl }
end

theorem transfer {I : Type} (embed : X → O) (prem : I → X → Prop)
 (formal : I → O → Prop) (answer : X → Prop) (goal : O → Prop)
 (enter : ∀ i x, prem i x → formal i (embed x))
 (leave : ∀ x, goal (embed x) → answer x)
 (verified : ∀ y, (∀ i,formal i y) → goal y) :
 ∀ x, (∀ i,prem i x) → answer x :=
 λ x h, leave x (verified (embed x) (λ i, enter i x (h i)))

theorem remote_failure : ∃ e : unit → bool, ∃ q : bool → Prop,
 (∃ y,¬ q y) ∧ (∀ x,q (e x)) :=
⟨λ _,tt,λ y,y=tt,⟨ff,dec_trivial⟩,λ _,rfl⟩

theorem wrong_reader : ∃ e : bool → bool, ∃ q : bool → Prop, ∃ d : bool → Prop,
 Reads e q ∧ ¬ (∀ x,d (e x) ↔ q x) :=
⟨id,λ b,b=tt,λ b,b=ff,⟨λ b,b=tt,λ _,iff.rfl⟩, λ h,bool.no_confusion ((h ff).mp rfl)⟩
end Process

/- Lean 3.42.1. Small checks on stated translations only. No imported libraries. -/
namespace Review

theorem fruit {A : Type} (c p g f : A → Prop)
 (hc : ∀ x, c x → f x) (hp : ∀ x, p x → f x) (hg : ∀ x, g x → f x) :
 ∀ x, c x ∨ p x ∨ g x → f x :=
λ x h, or.elim h (hc x) (λ w, or.elim w (hp x) (hg x))
theorem fruit_gap : ∃ offered fruit : bool → Prop,
 (∀ x, offered x → fruit x) ∧ offered tt ∧ fruit ff ∧ ¬ offered ff :=
⟨λ x,x=tt,λ _,true,λ _ _,trivial,rfl,trivial,dec_trivial⟩

theorem indexical : ∃ word ref : bool → bool, word tt = word ff ∧ ref tt ≠ ref ff :=
⟨λ _,tt,id,rfl,dec_trivial⟩
theorem night : ∃ N : bool → Prop, N ff ∧ ¬ N tt ∧ ¬ ∃ t, N t ∧ ¬ N t :=
⟨λ x,x=ff,rfl,dec_trivial,λ h,exists.elim h (λ t ht,ht.2 ht.1)⟩

theorem thalers : ∃ D : bool → ℕ, ∃ owns : bool → Prop,
 D tt = 100 ∧ D tt = D ff ∧ owns tt ∧ ¬ owns ff :=
⟨λ _,100,λ w,w=tt,rfl,rfl,rfl,dec_trivial⟩

theorem generation : ∃ gen : ℕ → ℕ → Prop,
 gen 0 1 ∧ gen 1 2 ∧ ¬ gen 0 2 :=
⟨λ a b,b=a+1,rfl,rfl,dec_trivial⟩

theorem extend : ∃ f : bool → bool → Prop, (f tt ff ↔ f ff ff) ∧ f tt tt ∧ ¬ f ff tt :=
⟨λ x a,a=tt ∧ x=tt,⟨λ h,absurd h.1 dec_trivial,λ h,absurd h.1 dec_trivial⟩,⟨rfl,rfl⟩,λ h,absurd h.2 dec_trivial⟩

theorem neutral : ∃ mix : bool → bool → bool,
 mix ff tt = mix tt tt ∧ mix tt ff ≠ mix tt tt :=
⟨λ a b,a && bnot b, rfl,dec_trivial⟩

theorem degree : ∃ p : ℕ → Prop, (∀ n, n < 10 → p n) ∧ ¬ p 10 :=
⟨λ n,n < 10,λ _ h,h,nat.lt_irrefl _⟩

def blocks (n : ℕ) : ℕ → ℕ
| 0 := 0
| (nat.succ m) := blocks m + n
theorem multiply (n m : ℕ) : blocks n m = n*m :=
begin induction m with m h, refl, change blocks n m + n = n * m.succ, rw [h,nat.mul_succ] end
def powN (n : ℕ) : ℕ → ℕ
| 0 := 1
| (nat.succ m) := powN m * n
theorem square (n : ℕ) : powN n 2 = n*n :=
by {change 1*n*n=n*n, rw [nat.one_mul]}
theorem inverse_problem : (∃ x : ℕ, x*0=0) ∧ ¬ ∀ a b : ℕ, a*0=b*0 → a=b :=
⟨⟨0,rfl⟩,λ h,absurd (h 0 1 rfl) dec_trivial⟩

theorem empty_identity {α : Type} (x : α) : x = x := rfl
theorem identity_info : ¬ ∀ (P : bool → Prop) (x : bool), x=x → P x :=
λ h,h (λ _,false) tt rfl

theorem miles : (6 : ℤ) + (-6) = 0 ∧ int.nat_abs (-6) = int.nat_abs 6
 ∧ (6 : ℤ) ≠ -6 := ⟨dec_trivial,rfl,dec_trivial⟩
theorem neither : ¬ ((0:ℤ) > 0 ∨ (0:ℤ) < 0) := dec_trivial
theorem blue : ∃ blue yellow : bool → Prop, (∀ x, blue x → ¬ yellow x) ∧
 (¬ blue ff ∧ ¬ yellow ff) ∧ blue tt :=
⟨λ x,x=tt,λ _,false,λ _ _,id,⟨dec_trivial,id⟩,rfl⟩
theorem incompatible {α : Type} (S C : α → Prop) (exclusive : ∀ x, S x → ¬ C x) :
 ¬ ∃ x, S x ∧ C x := λ h,exists.elim h (λ x hx,exclusive x hx.1 hx.2)
theorem roles : ∃ center rim : bool → Prop, (∃ x,center x) ∧ (∃ x,rim x)
 ∧ ¬ ∃ x,center x ∧ rim x :=
⟨λ x,x=ff,λ x,x=tt,⟨ff,rfl⟩,⟨tt,rfl⟩,λ h,exists.elim h (λ x hx,bool.no_confusion (hx.1.symm.trans hx.2))⟩

theorem force (F E : Prop) (h : F ↔ E) : (F → E) ∧ (E → F) := ⟨h.mp,h.mpr⟩

theorem poss : ∃ P : bool → Prop, (∃ x,P x) ∧ ¬ P ff :=
⟨λ x,x=tt,⟨tt,rfl⟩,dec_trivial⟩

theorem rain : ∃ water : bool → ℕ, ∃ causes : bool → bool → Prop,
 water ff=water tt ∧ causes ff tt ∧ ¬ causes tt ff ∧ ff ≠ tt :=
⟨λ _,1,λ a b,a=ff ∧ b=tt,rfl,⟨rfl,rfl⟩,λ h,absurd h.1 dec_trivial,dec_trivial⟩

theorem carriage : (1:ℤ)-0=0-(-1) ∧ (1:ℤ)≠0 := ⟨rfl,dec_trivial⟩

theorem rose_general {A C : Type} (petal : A → Prop) (colour : A → C → Prop)
 (red : C) (x : A) (domain : ∀ u, petal u → ∃ c, colour u c)
 (hx : petal x) (nr : ¬ colour x red) : ∃ c, colour x c ∧ c ≠ red :=
exists.elim (domain x hx) (λ c h,⟨c,h,λ e,nr (e ▸ h)⟩)
theorem rose_needed :
 ∃ C : bool → Prop, (∃ c,C c) ∧ ¬ ∃ c,C c ∧ c ≠ tt :=
⟨λ x,x=tt,⟨tt,rfl⟩,λ h,exists.elim h (λ c hc,hc.2 hc.1)⟩
theorem no_class : ∃ P Q : bool → Prop, (∀ x, P x → Q x) ∧
 (∃ x, ¬ P x ∧ Q x) ∧ (∃ x, ¬ P x ∧ ¬ Q x) :=
⟨λ _,false,λ x,x=tt,λ _ h,false.elim h,⟨tt,id,rfl⟩,⟨ff,id,dec_trivial⟩⟩
theorem restrict {A : Type} (P Q : A → Prop) (a : A) (h : ¬ P a) (q : Q a) :
 (∃ x,Q x ∧ ¬ P x) := ⟨a,q,h⟩

theorem relative : ∃ R : bool → bool → Prop, R tt tt ∧ ¬ R tt ff :=
⟨eq,rfl,dec_trivial⟩

theorem classify {A : Type} (S T G : A → Prop) (all : ∀ x, G x ↔ S x ∨ T x)
 (disj : ∀ x, S x → ¬ T x) (x : A) (hx : G x) (hn : ¬ S x) : T x ∧ ¬ (S x ∧ T x) :=
⟨or.elim ((all x).mp hx) (λ h,absurd h hn) id,λ h,disj x h.1 h.2⟩

theorem painting : ∃ r g d good : bool → Prop, r tt ∧ g tt ∧ d tt ∧
 r ff ∧ g ff ∧ d ff ∧ good ff ∧ ¬ good tt :=
⟨λ _,true,λ _,true,λ _,true,λ x,x=ff,trivial,trivial,trivial,trivial,trivial,trivial,rfl,dec_trivial⟩

theorem copper {A : Type} (metal conducts : A → Prop) (c : A)
 (hm : metal c) (all : ∀ x,metal x → conducts x) : conducts c := all c hm
theorem excluding {A : Type} (P : A → Prop) (c : A) :
 (∀ x,P x) ↔ P c ∧ (∀ x,x≠c → P x) :=
⟨λ h,⟨h c,λ x _,h x⟩,λ h x,by {cases classical.em (x=c) with he hn,exact he.symm ▸ h.1,exact h.2 x hn}⟩
theorem gap {A : Type} (c : A) : ∃ P : A → Prop, (∀ x,x≠c → P x) ∧ ¬ P c :=
⟨λ x,x≠c,λ _ h,h,λ h,h rfl⟩

theorem mediations {A B C : Type} (f : A → B) (g : B → C) (h : C → A)
 (x : A) (y : B) (z : C) :
 (∃ c, c=g (f x)) ∧ (∃ a, a=h (g y)) ∧ (∃ b, b=f (h z)) :=
⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
theorem cycle_gap : ∃ f g h : bool → bool, h (g (f ff)) ≠ ff :=
⟨id,id,bnot,dec_trivial⟩

theorem triple : 3*3+4*4 = 5*5 ∧ 3*3+4*4 ≠ 6*6 := ⟨rfl,dec_trivial⟩

theorem perp (a b c d : ℤ) :
 ((a+c)*(a+c)+(b+d)*(b+d) = a*a+b*b+(c*c+d*d)) ↔
 a*c+c*a+(b*d+d*b)=0 :=
begin
 have one : ∀ x y : ℤ, (x+y)*(x+y)=x*x+y*y+(x*y+y*x),
 { intros x y, rw [int.distrib_right,int.distrib_left,int.distrib_left],

   simp only [int.add_assoc, int.add_left_comm, int.add_comm] },
 have two : ∀ w x y z : ℤ, w+x+(y+z)=w+y+(x+z), from λ w x y z, by {rw [int.add_assoc,int.add_left_comm x y,← int.add_assoc]}, 
 rw [one,one,two (a*a+c*c),two (a*a) (c*c) (b*b) (d*d)],
 exact ⟨λ h, int.add_left_cancel (h.trans (int.add_zero _).symm), λ h, by rw [h,int.add_zero]⟩,
end

def Hneg (a : Prop × Prop) : Prop × Prop := (a.2,a.1 ∨ ¬ a.1)
def Hcon (a b : Prop × Prop) : Prop × Prop :=
 (a.1 ∧ b.1, ¬ a.1 ∨ ¬ b.1 ∨ (a.1 ∧ b.1 ∧ (¬ a.2 ∨ ¬ b.2)))
theorem hc_atom :
 let p : Prop × Prop := (true,true) in
 (Hcon p (Hneg p)).1 ∧ ¬ (Hcon p (Hneg p)).2 :=
⟨⟨trivial,trivial⟩,λ h,or.elim h (λ e,e trivial)
 (λ h,or.elim h (λ e,e trivial)
 (λ a,or.elim a.2.2 (λ e,e trivial) (λ e,e (or.inl trivial))))⟩
theorem hc_neg_false (a : Prop × Prop) : (Hneg a).2 := classical.em _

theorem bounds_three : 2*3-1 = 5 ∧ 2*3=6 ∧ 2*3-1 ≠ 2*3 := ⟨rfl,rfl,dec_trivial⟩
end Review

/- Independent excerpts for the narrated examples. Lean 3.42.1. -/
namespace Camera
theorem rose (R D C : Prop) (r : R) (n : ¬ D)
    (h : R → C) : C := h r

theorem rose_short (R C : Prop) (r : R)
    (h : R → C) : C := h r

theorem rose_counter :
    ∃ R D C : Prop, R ∧ ¬ D ∧ (D → C) ∧ ¬ C :=
⟨true, false, false, trivial, id, id, id⟩

theorem chain (A B C : Prop) (a : A)
    (f : A → B) (g : B → C) : C := g (f a)

theorem equal_ends {T : Type} (x y z : T)
    (hx : x = z) (hy : y = z) : x = y :=
hx.trans hy.symm

theorem some_not_all :
    ∃ P : bool → Prop, (∃ x, P x) ∧ ¬ (∃ x, ¬ P x) :=
⟨λ _, true, ⟨tt,trivial⟩, λ h, exists.elim h (λ _ hn, hn trivial)⟩

theorem not_red_two (R B : Prop) (casesRB : R ∨ B)
    (nr : ¬ R) : B :=
or.elim casesRB (λ r, absurd r nr) id

theorem fail_with_green :
    ∃ R B G : Prop, (R ∨ B ∨ G) ∧ ¬ R ∧ ¬ B ∧ G :=
⟨false, false, true, or.inr (or.inr trivial), id, id, trivial⟩

theorem reverse_counter :
    ∃ A B : Prop, (A → B) ∧ B ∧ ¬ A :=
⟨false,true,λ _,trivial,trivial,id⟩

theorem arbitrary_cut (n : ℕ) :
    ∃ P : ℕ → Prop, (∀ k, k < n → P k) ∧ ¬ P n :=
⟨λ k, k < n, λ k h,h,nat.lt_irrefl n⟩

theorem stage_rule (a b c d : Prop) (ha : a) (hb : b)
    (f : a ∧ b → c) (g : a ∧ b → d) : c ∧ d :=
⟨f ⟨ha,hb⟩,g ⟨ha,hb⟩⟩

theorem colour_left (red yellow white : Prop)
    (one : red ∨ yellow ∨ white) (nr : ¬ red) :
    yellow ∨ white :=
or.elim one (λ h, absurd h nr) id

theorem yellow_not_forced :
    ∃ red yellow white : Prop, (red ∨ yellow ∨ white) ∧ ¬ red ∧ ¬ yellow ∧ white :=
⟨false,false,true,or.inr (or.inr trivial),id,id,trivial⟩

theorem list_complete (A B G : Prop) (entries : A ∧ B ∧ G) : G := entries.2.2
theorem list_gap : ∃ A B G : Prop, A ∧ B ∧ ¬ G :=
⟨true,true,false,trivial,trivial,id⟩

def other (x : bool) := bnot x
theorem shared_role (x : bool) : x ≠ other x ∧ x = other (other x) :=
by cases x; unfold other; exact dec_trivial

end Camera

/- Lean 3.42.1 · 《小逻辑》§§86–89 的两种局部重构。只需 Lean 自带的 内置库。
   A 是本例的分析性释义。B 检验 Priest (2023) §§3–4 的非爆炸性与扬弃条件。
   所有哲学性条件都是参数或明示的定义。 -/
namespace Hegel

def Blank {C D : Type} (F : C → D → Prop) (x : C) : Prop :=
  ∀ d, ¬ F x d

def SameContent {C D : Type} (F : C → D → Prop) (x y : C) : Prop :=
  ∀ d, F x d ↔ F y d

def Mutual {C : Type} (T : C → C → Prop) (x y : C) : Prop :=
  T x y ∧ T y x

theorem sameContent {C D : Type} {F : C → D → Prop} {b n : C}
    (hb : Blank F b) (hn : Blank F n) : SameContent F b n :=
  λ d, ⟨λ h, absurd h (hb d), λ h, absurd h (hn d)⟩

def emptyContent (_x _d : bool) : Prop := false
def opposed (x y : bool) : Prop := x ≠ y
def stationary (_x _y : bool) : Prop := false

theorem staticCountermodel :
    Blank emptyContent tt ∧ Blank emptyContent ff ∧
    opposed tt ff ∧ opposed ff tt ∧
    SameContent emptyContent tt ff ∧
    ¬ Mutual stationary tt ff :=
  ⟨λ _, id, λ _, id, (by { unfold opposed, exact dec_trivial }), (by { unfold opposed, exact dec_trivial }),
   sameContent (λ _, id) (λ _, id), λ h, h.1⟩

def Bridge {C D : Type} (F : C → D → Prop) (O T : C → C → Prop) : Prop :=
  ∀ x y, O x y → SameContent F x y → T x y

theorem withBridge {C D : Type} {F : C → D → Prop} {O T : C → C → Prop}
    {b n : C} (hb : Blank F b) (hn : Blank F n)
    (obn : O b n) (onb : O n b) (rule : Bridge F O T) : Mutual T b n :=
  ⟨rule b n obn (sameContent hb hn), rule n b onb (sameContent hn hb)⟩

theorem movingModel :
    Bridge emptyContent opposed opposed ∧ Mutual opposed tt ff :=
  ⟨λ _ _ h _, h, ⟨(by { unfold opposed, exact dec_trivial }), (by { unfold opposed, exact dec_trivial })⟩⟩

def Value := Prop × Prop
def Admissible (v : Value) : Prop := v.1 ∨ v.2
def NegV (v : Value) : Value := (v.2, v.1)
def AndV (v w : Value) : Value := (v.1 ∧ w.1, v.2 ∨ w.2)
def Designated (v : Value) : Prop := v.1
def bothV : Value := (true, true)
def falseV : Value := (false, true)

def dagger (v : Value) : Value := (v.1 ∧ v.2, ¬ (v.1 ∧ v.2))

theorem sublation {v : Value} (h : Designated (AndV v (NegV v))) :
    Designated (AndV v (NegV v)) ∧ Designated (NegV (AndV v (NegV v))) ∧
    Designated (dagger v) ∧ ¬ Designated (NegV (dagger v)) :=
  ⟨h, or.inl h.2, h, λ hn, hn h⟩

theorem sublationExample :
    Designated (dagger bothV) ∧ ¬ Designated (NegV (dagger bothV)) :=
  ⟨⟨trivial, trivial⟩, λ hn, hn ⟨trivial, trivial⟩⟩

theorem noExplosion :
    ∃ p q : Value, Admissible p ∧ Admissible q ∧
      Designated (AndV p (NegV p)) ∧ ¬ Designated q :=
  ⟨bothV, falseV, or.inl trivial, or.inr trivial, ⟨trivial, trivial⟩, id⟩

theorem explosionInProp {P Q : Prop} (h : P ∧ ¬ P) : Q :=
  absurd h.1 h.2

end Hegel

/- Independent comparison models, Lean 3.42.1. Not part of section counts.
   Codes L H W P B N refer to the companion reading guide. -/
namespace Lenses

def Arrow (u v : Prop × Prop) : Prop := (u.1 → v.1) ∧ (u.2 → v.2)
def leftE (a : Prop) : Prop × Prop := (a,false)
def rightE (a : Prop) : Prop × Prop := (a,true)
def forget (x : Prop × Prop) : Prop := x.1
theorem L_identity (x : Prop × Prop) : Arrow x x := ⟨id,id⟩
theorem L_comp {x y z : Prop × Prop} (f : Arrow x y) (g : Arrow y z) : Arrow x z :=
⟨λ a, g.1 (f.1 a), λ a, g.2 (f.2 a)⟩
theorem L_left (a : Prop) (x : Prop × Prop) :
  Arrow (leftE a) x ↔ (a → forget x) :=
⟨λ h,h.1, λ f,⟨f,λ h,false.elim h⟩⟩
theorem L_right (a : Prop) (x : Prop × Prop) :
  (forget x → a) ↔ Arrow x (rightE a) :=
⟨λ f,⟨f,λ _,trivial⟩, λ h,h.1⟩
theorem L_fully_faithful (a b : Prop) :
  (Arrow (leftE a) (leftE b) ↔ (a → b)) ∧
  (Arrow (rightE a) (rightE b) ↔ (a → b)) :=
⟨L_left a (leftE b), (L_right b (rightE a)).symm⟩
theorem L_section (a : Prop) : forget (leftE a) = a ∧ forget (rightE a) = a := ⟨rfl,rfl⟩
theorem L_comparison (a : Prop) :
  Arrow (leftE a) (rightE a) ∧ ¬ Arrow (rightE a) (leftE a) :=
⟨⟨id,λ _,trivial⟩, λ h,h.2 trivial⟩

def DistinctRoles {A : Type} (V : A → A → Prop) (x y : A) :=
  V x y ∧ V y x ∧ x ≠ y
theorem H_emergence {A : Type} (V : A → A → Prop) (x y : A)
  (away : V x y) (back : V y x) (proper : ∀ a, ¬ V a a) :
  DistinctRoles V x y := ⟨away,back,λ e,by {cases e, exact proper x away}⟩
theorem H_collapse : ∃ V : unit → unit → Prop, V () () ∧ V () () ∧ ¬ DistinctRoles V () () :=
⟨λ _ _,true,trivial,trivial,λ h,h.2.2 rfl⟩

inductive hue | red | blue | green
open hue
theorem W_exclusion (x : hue) : ¬ (x = red ∧ x = blue) :=
λ h, hue.no_confusion (h.1.symm.trans h.2)
theorem W_third : ∃ x : hue, x ≠ red ∧ x ≠ blue :=
⟨green,λ h,hue.no_confusion h,λ h,hue.no_confusion h⟩
theorem W_independent : ∃ r b : bool, r = tt ∧ b = tt := ⟨tt,tt,rfl,rfl⟩

def Pos (v : bool × bool) := v.1 = tt
def Neg (v : bool × bool) := v.2 = tt
def flip (v : bool × bool) : bool × bool := (v.2,v.1)
theorem P_involution (v : bool × bool) : flip (flip v) = v := by cases v; refl
theorem P_not_everything : ∃ v q : bool × bool,
  Pos v ∧ Neg v ∧ Neg q ∧ ¬ Pos q :=
⟨(tt,tt),(ff,tt),rfl,rfl,rfl,λ h,bool.no_confusion h⟩
theorem P_no_dynamics : ∃ R : (bool × bool) → (bool × bool) → Prop,
  Pos (tt,tt) ∧ Neg (tt,tt) ∧ ¬ (∃ y, R (tt,tt) y) :=
⟨λ _ _,false,rfl,rfl,λ h,exists.elim h (λ _ e,e)⟩

def entails {A : Type} (I : A → A → Prop) (x y : A) := ∀ z, I z y → I z x
theorem B_refl {A : Type} (I : A → A → Prop) (x : A) : entails I x x := λ _,id
theorem B_trans {A : Type} (I : A → A → Prop) (x y z : A)
  (h : entails I x y) (k : entails I y z) : entails I x z := λ w t,h w (k w t)

inductive shape | sq | tri | circ | poly
open shape
def clash : shape → shape → Prop
| circ sq := true | sq circ := true
| circ poly := true | poly circ := true
| tri sq := true | sq tri := true
| circ tri := true | tri circ := true
| _ _ := false
theorem B_square : entails clash sq poly :=
begin
  intro z, cases z,
  exact λ h, false.elim h,
  exact λ h, false.elim h,
  exact λ _, trivial,
  exact λ h, false.elim h
end
theorem B_strict : ¬ entails clash poly sq := λ h,h tri trivial

theorem N_heap (Heap : ℕ → Prop) (start : ¬ Heap 0)
  (later : ∃ n, Heap n) : ¬ (∀ n, ¬ Heap n → ¬ Heap (n+1)) :=
λ h, exists.elim later (λ n hn, (nat.rec_on n start (λ k hk, h k hk) : ¬ Heap n) hn)
theorem N_threshold : ∃ threshold : bool → ℕ, ∃ t : ℕ,
  threshold ff ≤ t ∧ ¬ threshold tt ≤ t :=
⟨λ b, cond b 3 2, 2, dec_trivial, dec_trivial⟩
theorem N_stages : ∃ visible : bool → Prop, visible ff ∧ ¬ visible tt ∧
  ¬ (∃ t, visible t ∧ ¬ visible t) :=
⟨λ t,t = ff,rfl,dec_trivial,λ h,exists.elim h (λ t ht,ht.2 ht.1)⟩
end Lenses

/- Lean 3.42.1. 每个 S 编号对应一个主检验。X 开头是补充对照。
   被保留的是这套形式化的结论。无需外部数学库。 -/
namespace Audit

theorem X039 (n : ℕ) : ∃ P : ℕ → Prop, (∀ k, k < n → P k) ∧ ¬ (∀ k, P k) :=
⟨λ k, k < n, λ k h, h, λ h, nat.lt_irrefl n (h n)⟩

theorem X086 {A : Type} (fits first : A → Prop) (b : A)
  (hb : fits b) (need : ∀ x, first x → fits x)
  (one : ∀ x y, fits x → fits y → x = y) (existsFirst : ∃ x, first x) : first b :=
exists.elim existsFirst (λ x hx, (one x b (need x hx) hb) ▸ hx)

def walk {A : Type} (f : A → A) (x : A) : ℕ → A
| 0 := x
| (nat.succ n) := f (walk n)
theorem S093 {A : Type} (f : A → A) (R : A → A → Prop) (h : ∀ x, R x (f x))
  (x : A) (n : ℕ) : R (walk f x n) (walk f x (nat.succ n)) := h _
@[derive decidable_eq] inductive point | p | q | r
open point
def step : point → point | p := q | q := r | r := p
theorem S095 : (∀ x, x ≠ step x) ∧ step (step p) ≠ p :=
⟨λ x, by cases x; exact dec_trivial, by exact dec_trivial⟩
theorem S102 (m n : ℕ) : m * n = n * m := nat.mul_comm m n

theorem X102 : ∃ f : ℕ → ℕ → ℕ, f 2 3 ≠ 2+3 ∧ f 2 3 ≠ 2*3 ∧ f 2 3 ≠ (2*2*2) :=
⟨λ m n, m*m+n, dec_trivial, dec_trivial, dec_trivial⟩
theorem S108 : ∃ Q : ℕ → Prop, (Q 1 ↔ Q 2) ∧ Q 2 ∧ ¬ Q 3 :=
⟨λ n, n < 3, dec_trivial, dec_trivial, dec_trivial⟩

theorem S115 : ∃ f : bool → ℕ, tt ≠ ff ∧ f tt = f ff ∧ f tt = f tt :=
⟨λ _, 1, dec_trivial, rfl, rfl⟩
theorem S117 : ∃ mark : bool → bool, (∀ x : bool, x = x) ∧
  (∀ x y, x ≠ y → mark x ≠ mark y) ∧ mark tt ≠ mark ff :=
⟨id, λ _, rfl, λ _ _ h, h, (show tt ≠ ff, from dec_trivial)⟩
theorem S119 : ∃ pos neg : point → Prop, (∀ x, ¬ (pos x ∧ neg x)) ∧
  pos p ∧ neg q ∧ ¬ (pos r ∨ neg r) ∧ (pos r ∨ ¬ pos r) :=
⟨λ x, x = p, λ x, x = q, λ x h, point.no_confusion (h.1.symm.trans h.2),
 rfl, rfl, λ h, or.elim h (λ e, point.no_confusion e) (λ e, point.no_confusion e),
 or.inr (λ e, point.no_confusion e)⟩
theorem X119 (P : Prop) : P ∨ ¬ P := classical.em P
theorem S121 {A : Type} (G : A → A → Prop)
  (h : ∀ x, ∃ y, y ≠ x ∧ G y x) (x : A) : ∃ y, G y x :=
exists.elim (h x) (λ y hy, ⟨y, hy.2⟩)

def possible (P : unit → Prop) := ∃ w, P w
def necessary (P : unit → Prop) := ∀ w, P w
def contingent (P : unit → Prop) := possible P ∧ ¬ necessary P
theorem S144 : ∃ P : unit → Prop, possible P ∧ necessary P ∧ ¬ contingent P :=
⟨λ _, true, ⟨(),trivial⟩, λ _,trivial, λ h, h.2 (λ _,trivial)⟩

theorem S147 : ∃ A B E : bool → Prop, (∀ w, E w → A w) ∧ (∀ w, E w → B w) ∧
  E ff ∧ A tt ∧ B tt ∧ ¬ E tt :=
⟨λ _,true, λ _,true, λ w, w = ff, λ _ _,trivial, λ _ _,trivial, rfl,trivial,trivial,dec_trivial⟩
theorem X147 {I W : Type} (C : I → W → Prop) (E : W → Prop)
  (enough : ∀ w, (∀ i, C i w) → E w) : ∀ w, ¬ E w → ¬ (∀ i, C i w) :=
λ w hno hall, hno (enough w hall)
theorem S153 : ∃ R : bool → bool → Prop, R ff tt ∧ (∃ y, R ff y) ∧ ¬ R ff ff :=
⟨λ x y, x = ff ∧ y = tt, ⟨rfl,rfl⟩, ⟨tt,rfl,rfl⟩, λ h, bool.no_confusion h.2⟩
theorem S166 : ∃ P : bool → Prop, P ff ∧ ¬ (∀ x, P x ↔ x = ff) :=
⟨λ _, true, trivial, λ h, bool.no_confusion ((h tt).mp trivial)⟩
theorem S170 {A : Type} (has : A → Prop) (p q : A)
  (hp : has p) (hq : has q) (hne : q ≠ p) :
  (∀ x, x = p → has x) ∧ ¬ (∀ x, has x → x = p) :=
⟨λ x hx, hx.symm ▸ hp, λ h, hne (h q hq)⟩
theorem S175 : ∃ P : bool → Prop, (∃ x, P x) ∧ ¬ (∃ x, ¬ P x) :=
⟨λ _, true, ⟨tt,trivial⟩, λ h, exists.elim h (λ _ hn, hn trivial)⟩
theorem S183 {A : Type} (B G : A → Prop) (x : A) (hx : B x)
  (rule : ∀ y, B y → G y) : G x := rule x hx
theorem S184 {A : Type} (B C G H : A → Prop) (x : A) (h : B x ∧ C x)
  (g : ∀ y, B y → G y) (k : ∀ y, C y → H y) : G x ∧ H x :=
⟨g x h.1,k x h.2⟩
theorem S188 {A : Type} (x y z : A) (hx : x = z) (hy : y = z) : x = y :=
hx.trans hy.symm
theorem S190 {A : Type} (human mortal : A → Prop) (gaius : A)
  (all : ∀ x, human x → mortal x) (person : human gaius) : mortal gaius := all gaius person
theorem S210 {A : Type} (start middle finish : A) (h : start = middle)
  (k : middle = finish) : start = finish := h.trans k

theorem X086_two : ∃ fits first : bool → Prop, (∃ x, first x) ∧
  (∀ x, first x → fits x) ∧ fits ff ∧ ¬ first ff :=
⟨λ _, true, λ x, x = tt, ⟨tt,rfl⟩, λ _ _, trivial, trivial, dec_trivial⟩

theorem X131 : ∃ shines develops appears : bool → Prop, shines ff ∧ develops tt ∧
  (∀ x, develops x → appears x) ∧ ¬ appears ff :=
⟨λ _, true, λ x, x = tt, λ x, x = tt, trivial, rfl, λ _ h,h, dec_trivial⟩

theorem X173 : ∃ rose red colour : bool → Prop, (∀ x, red x → colour x) ∧
  red tt ∧ rose ff ∧ ¬ red ff ∧ ¬ colour ff :=
⟨λ x,x = ff, λ x,x = tt, λ x,x = tt, λ _ h,h, rfl,rfl,dec_trivial,dec_trivial⟩
theorem X173_plus {A : Type} (rose red colour : A → Prop) (x : A)
  (colourOfRoses : ∀ u, rose u → colour u) (hr : rose x) (hn : ¬ red x) :
  colour x ∧ ¬ red x := ⟨colourOfRoses x hr, hn⟩

theorem X222 : ∃ released : bool → Prop, released ff ∧ ¬ (∀ x, released x) :=
⟨λ x, x = ff, rfl, λ h, bool.no_confusion (h tt)⟩

end Audit

/- Generated by verify.py. True = tt, false = ff. -/
namespace Grid
def andB (a b : bool) := a && b
def orB (a b : bool) := a || b
def impB (a b : bool) := bnot a || b
def iffB (a b : bool) := andB (impB a b) (impB b a)

theorem S001 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S001_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S002 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S002_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S003 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S003_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S005 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S005_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S006 (a b : bool) : (impB (andB (impB a b) (impB b a)) (iffB a b)) = tt :=
  by cases a; cases b; refl
theorem S006_sat : ∃ a b : bool, (andB (impB a b) (impB b a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S008 (a b c : bool) : (impB (andB (impB a b) (andB a (bnot c))) (andB b (bnot c))) = tt :=
  by cases a; cases b; cases c; refl
theorem S008_sat : ∃ a b c : bool, (andB (impB a b) (andB a (bnot c))) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem S009 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S009_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S010 (a b : bool) : (impB (impB a b) (bnot (andB a (bnot b)))) = tt :=
  by cases a; cases b; refl
theorem S010_sat : ∃ a b : bool, (impB a b) = tt :=
  ⟨ff, ff, rfl⟩

theorem S012 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S012_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S013 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S013_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S014 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S014_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S015 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S015_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S017 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S017_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S019 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S019_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S020 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S020_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S022 : ∃ a b c : bool, (andB (impB a b) (bnot (impB c b))) = tt :=
  ⟨ff, ff, tt, rfl⟩
theorem S022_joint : ∃ a b c : bool, (andB (impB a b) (impB c b)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S023 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S023_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S024 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S024_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S029 (a b c : bool) : (impB (andB a (andB (impB b c) (impB a (bnot c)))) (bnot b)) = tt :=
  by cases a; cases b; cases c; refl
theorem S029_sat : ∃ a b c : bool, (andB a (andB (impB b c) (impB a (bnot c)))) = tt :=
  ⟨tt, ff, ff, rfl⟩

theorem S031 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S031_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S032 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S032_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S033 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S033_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S036 (a b c : bool) : (impB (andB (impB a b) (andB (impB c (bnot b)) c)) (bnot a)) = tt :=
  by cases a; cases b; cases c; refl
theorem S036_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB c (bnot b)) c)) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem S038 (a b c : bool) : (impB (andB (impB a (andB b c)) (bnot c)) (bnot a)) = tt :=
  by cases a; cases b; cases c; refl
theorem S038_sat : ∃ a b c : bool, (andB (impB a (andB b c)) (bnot c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S039 : ∃ a b : bool, (andB a (bnot (andB a b))) = tt :=
  ⟨tt, ff, rfl⟩
theorem S039_joint : ∃ a b : bool, (andB a (andB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem S040 : ∃ a b : bool, (andB (bnot a) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩
theorem S040_joint : ∃ a b : bool, (andB (bnot a) b) = tt :=
  ⟨ff, tt, rfl⟩

theorem S043 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S043_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S044 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S044_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S045 (a b c : bool) : (impB (andB (impB a (bnot b)) (andB b (impB c a))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S045_sat : ∃ a b c : bool, (andB (impB a (bnot b)) (andB b (impB c a))) = tt :=
  ⟨ff, tt, ff, rfl⟩

theorem S046 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S046_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S047 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S047_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S048 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S048_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S049 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S049_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S051 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S051_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S054 : ∃ a b c : bool, (andB (andB a (bnot b)) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S054_joint : ∃ a b c : bool, (andB (andB a (bnot b)) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S055 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S055_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S058 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S058_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S060 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S060_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S062 (a b c : bool) : (impB (andB (impB a b) (impB c (bnot b))) (impB a (bnot c))) = tt :=
  by cases a; cases b; cases c; refl
theorem S062_sat : ∃ a b c : bool, (andB (impB a b) (impB c (bnot b))) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S063 : ∃ a b c : bool, (andB (andB (impB a b) (bnot b)) (bnot c)) = tt :=
  ⟨ff, ff, ff, rfl⟩
theorem S063_joint : ∃ a b c : bool, (andB (andB (impB a b) (bnot b)) c) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem S064 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S064_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S066 (a b c : bool) : (impB (andB a (andB b (impB b c))) (bnot (impB a (bnot c)))) = tt :=
  by cases a; cases b; cases c; refl
theorem S066_sat : ∃ a b c : bool, (andB a (andB b (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S067 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S067_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S068 (a b : bool) : (impB (andB a b) (bnot (impB a (bnot b)))) = tt :=
  by cases a; cases b; refl
theorem S068_sat : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S070 : ∃ a b c : bool, (andB (andB (impB a b) (impB b a)) (bnot c)) = tt :=
  ⟨ff, ff, ff, rfl⟩
theorem S070_joint : ∃ a b c : bool, (andB (andB (impB a b) (impB b a)) c) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem S071 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S071_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S072 (a b : bool) : (impB (andB (impB a b) a) b) = tt :=
  by cases a; cases b; refl
theorem S072_sat : ∃ a b : bool, (andB (impB a b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem S073 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S073_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S074 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S074_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S075 : ∃ a b : bool, (andB a (bnot (andB a b))) = tt :=
  ⟨tt, ff, rfl⟩
theorem S075_joint : ∃ a b : bool, (andB a (andB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem S076 : ∃ a b c : bool, (andB a (bnot (andB b c))) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S076_joint : ∃ a b c : bool, (andB a (andB b c)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S079 (a b c d : bool) : (impB (andB (impB a (andB b (andB c d))) (bnot c)) (bnot a)) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S079_sat : ∃ a b c d : bool, (andB (impB a (andB b (andB c d))) (bnot c)) = tt :=
  ⟨ff, ff, ff, ff, rfl⟩

theorem S081 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S081_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S082 (a b c d : bool) : (impB (andB a (andB (impB a b) (andB (impB b c) (impB c d)))) d) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S082_sat : ∃ a b c d : bool, (andB a (andB (impB a b) (andB (impB b c) (impB c d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S085 : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S085_joint : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S086 : ∃ a b c : bool, (andB (andB (impB a b) (andB b c)) (bnot a)) = tt :=
  ⟨ff, tt, tt, rfl⟩
theorem S086_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB b c)) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S087 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S087_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S088 : ∃ a b c d : bool, (andB (andB a b) (bnot (andB c d))) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩
theorem S088_joint : ∃ a b c d : bool, (andB (andB a b) (andB c d)) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S089 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S089_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S092 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot (andB b c))) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S092_joint : ∃ a b c : bool, (andB (andB a (impB a b)) (andB b c)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S094 (a b : bool) : (impB (andB (impB b (bnot a)) a) (bnot b)) = tt :=
  by cases a; cases b; refl
theorem S094_sat : ∃ a b : bool, (andB (impB b (bnot a)) a) = tt :=
  ⟨tt, ff, rfl⟩

theorem S096 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S096_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S097 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S097_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S098 : ∃ a b c d : bool, (andB (andB a (andB b (impB b c))) (bnot d)) = tt :=
  ⟨tt, tt, tt, ff, rfl⟩
theorem S098_joint : ∃ a b c d : bool, (andB (andB a (andB b (impB b c))) d) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S100 (a b c d : bool) : (impB (andB a (andB c (andB (impB a b) (impB c d)))) (andB b d)) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S100_sat : ∃ a b c d : bool, (andB a (andB c (andB (impB a b) (impB c d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S103 (a b : bool) : (impB (andB (impB a b) (impB b a)) (andB (bnot (andB a (bnot b))) (bnot (andB b (bnot a))))) = tt :=
  by cases a; cases b; refl
theorem S103_sat : ∃ a b : bool, (andB (impB a b) (impB b a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S104 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S104_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S109 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S109_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S110 (a b c : bool) : (impB (andB a (andB b (impB b c))) (andB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S110_sat : ∃ a b c : bool, (andB a (andB b (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S112 : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) (bnot (bnot c))) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem S112_joint : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩

theorem S114 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S114_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S116 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S116_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S118 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S118_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S122 : ∃ a b c : bool, (andB (andB (bnot a) (bnot b)) (bnot (bnot c))) = tt :=
  ⟨ff, ff, tt, rfl⟩
theorem S122_joint : ∃ a b c : bool, (andB (andB (bnot a) (bnot b)) (bnot c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S123 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S123_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S124 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S124_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S126 (a b c : bool) : (impB (andB (impB a b) (andB (impB c (bnot b)) c)) (bnot a)) = tt :=
  by cases a; cases b; cases c; refl
theorem S126_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB c (bnot b)) c)) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem S127 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S127_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S128 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S128_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S129 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S129_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S131 : ∃ a b c : bool, (andB (andB a (impB b c)) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S131_joint : ∃ a b c : bool, (andB (andB a (impB b c)) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S132 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S132_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S133 (a b c : bool) : (impB (andB a (andB b (impB c (bnot a)))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S133_sat : ∃ a b c : bool, (andB a (andB b (impB c (bnot a)))) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem S135 (a b c : bool) : (impB (andB (impB a b) (impB b (bnot c))) (impB a (bnot c))) = tt :=
  by cases a; cases b; cases c; refl
theorem S135_sat : ∃ a b c : bool, (andB (impB a b) (impB b (bnot c))) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S136 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S136_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S137 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S137_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S139 (a b : bool) : (impB (andB (impB a b) (impB b a)) (andB (impB (bnot b) (bnot a)) (impB (bnot a) (bnot b)))) = tt :=
  by cases a; cases b; refl
theorem S139_sat : ∃ a b : bool, (andB (impB a b) (impB b a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S140 : ∃ a b c : bool, (andB c (bnot (impB a b))) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem S140_joint : ∃ a b c : bool, (andB c (impB a b)) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem S142 (a b c : bool) : (impB (impB a (andB b c)) (andB (impB (bnot b) (bnot a)) (impB (bnot c) (bnot a)))) = tt :=
  by cases a; cases b; cases c; refl
theorem S142_sat : ∃ a b c : bool, (impB a (andB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S143 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S143_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S148 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S148_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S154 (a b c d : bool) : (impB (andB a (andB b (andB (impB b c) (impB (andB a c) d)))) d) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S154_sat : ∃ a b c d : bool, (andB a (andB b (andB (impB b c) (impB (andB a c) d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S155 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S155_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S158 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S158_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S159 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S159_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S160 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S160_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S162 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S162_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S164 : ∃ a b : bool, (andB a (bnot (bnot b))) = tt :=
  ⟨tt, tt, rfl⟩
theorem S164_joint : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩

theorem S167 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S167_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S168 (a b : bool) : (impB (impB (bnot b) (bnot a)) (impB a b)) = tt :=
  by cases a; cases b; refl
theorem S168_sat : ∃ a b : bool, (impB (bnot b) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S169 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S169_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S172 (a b c : bool) : (impB (andB a (andB (bnot b) (impB c b))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S172_sat : ∃ a b c : bool, (andB a (andB (bnot b) (impB c b))) = tt :=
  ⟨tt, ff, ff, rfl⟩

theorem S173 : ∃ a b c : bool, (andB (andB a (andB (bnot b) (impB b c))) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S173_joint : ∃ a b c : bool, (andB (andB a (andB (bnot b) (impB b c))) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S176 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S176_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S177 (a b c : bool) : (impB (andB (iffB a (orB b c)) (andB (bnot (andB b c)) (andB a (bnot b)))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S177_sat : ∃ a b c : bool, (andB (iffB a (orB b c)) (andB (bnot (andB b c)) (andB a (bnot b)))) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S179 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S179_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S185 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S185_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S191 (a b c : bool) : (impB (andB (impB a (orB b c)) (andB a (bnot c))) b) = tt :=
  by cases a; cases b; cases c; refl
theorem S191_sat : ∃ a b c : bool, (andB (impB a (orB b c)) (andB a (bnot c))) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem S193 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S193_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S194 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S194_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S195 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S195_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S196 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem S196_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem S198 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S198_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S199 : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S199_joint : ∃ a b c : bool, (andB (andB a (impB a (bnot b))) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S200 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S200_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S203 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S203_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S205 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S205_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S207 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S207_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S209 (a b c : bool) : (impB (andB a (andB (impB a b) (impB c (bnot b)))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S209_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB c (bnot b)))) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem S211 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S211_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S212 (a b c d : bool) : (impB (andB a (andB (impB a b) (andB (impB b c) (impB c d)))) d) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S212_sat : ∃ a b c d : bool, (andB a (andB (impB a b) (andB (impB b c) (impB c d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S213 (a b c : bool) : (impB (andB (impB c a) (iffB a b)) (impB c b)) = tt :=
  by cases a; cases b; cases c; refl
theorem S213_sat : ∃ a b c : bool, (andB (impB c a) (iffB a b)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S215 (a b c d : bool) : (impB (andB a (andB b (andB (impB b (bnot c)) (impB (andB a d) c)))) (bnot d)) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S215_sat : ∃ a b c d : bool, (andB a (andB b (andB (impB b (bnot c)) (impB (andB a d) c)))) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩

theorem S216 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S216_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S218 : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem S218_joint : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem S220 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S220_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S222 : ∃ a b c : bool, (andB (andB a (impB b c)) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem S222_joint : ∃ a b c : bool, (andB (andB a (impB b c)) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem S231 (a b c : bool) : (impB (andB (impB a b) (impB b c)) (impB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem S231_sat : ∃ a b c : bool, (andB (impB a b) (impB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S232 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S232_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S234 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S234_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S236 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem S236_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S238 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S238_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem S239 (a b c d : bool) : (impB (andB a (andB b (andB (impB a c) (impB b d)))) (andB c d)) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem S239_sat : ∃ a b c d : bool, (andB a (andB b (andB (impB a c) (impB b d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem S241 (a b c : bool) : (impB (impB a (andB b c)) (impB (orB (bnot b) (bnot c)) (bnot a))) = tt :=
  by cases a; cases b; cases c; refl
theorem S241_sat : ∃ a b c : bool, (impB a (andB b c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem S244 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem S244_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A001 : ∃ a b : bool, (andB (impB a b) (bnot (bnot a))) = tt :=
  ⟨tt, tt, rfl⟩
theorem A001_joint : ∃ a b : bool, (andB (impB a b) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem A002 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem A002_joint : ∃ a b : bool, (andB (andB a (impB b a)) b) = tt :=
  ⟨tt, tt, rfl⟩

theorem A005 : ∃ a b c : bool, (andB (impB a b) (bnot (impB a c))) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem A005_joint : ∃ a b c : bool, (andB (impB a b) (impB a c)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem A006 : ∃ a b : bool, (andB (impB a b) (bnot (iffB a b))) = tt :=
  ⟨ff, tt, rfl⟩
theorem A006_joint : ∃ a b : bool, (andB (impB a b) (iffB a b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem A010 : ∃ a b : bool, (andB (impB a b) (bnot (bnot a))) = tt :=
  ⟨tt, tt, rfl⟩
theorem A010_joint : ∃ a b : bool, (andB (impB a b) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem A013 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem A013_joint : ∃ a b : bool, (andB (andB a (impB b a)) b) = tt :=
  ⟨tt, tt, rfl⟩

theorem A014 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A014_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A017 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A017_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A022 (a b c : bool) : (impB (andB (impB a b) (impB c a)) (impB c b)) = tt :=
  by cases a; cases b; cases c; refl
theorem A022_sat : ∃ a b c : bool, (andB (impB a b) (impB c a)) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem A023 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A023_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A031 : ∃ a b c : bool, (andB (andB a (andB b (impB a b))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem A031_joint : ∃ a b c : bool, (andB (andB a (andB b (impB a b))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A039 (a b : bool) : (impB (andB a (impB a b)) (andB a b)) = tt :=
  by cases a; cases b; refl
theorem A039_sat : ∃ a b : bool, (andB a (impB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem A040 (a b : bool) : (impB (andB (bnot a) (orB a b)) b) = tt :=
  by cases a; cases b; refl
theorem A040_sat : ∃ a b : bool, (andB (bnot a) (orB a b)) = tt :=
  ⟨ff, tt, rfl⟩

theorem A044 : ∃ a b : bool, (andB (impB a b) (bnot (bnot a))) = tt :=
  ⟨tt, tt, rfl⟩
theorem A044_joint : ∃ a b : bool, (andB (impB a b) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem A060 : ∃ a b c : bool, (andB (andB a (andB (impB a b) (impB c b))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem A060_joint : ∃ a b c : bool, (andB (andB a (andB (impB a b) (impB c b))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A063 (a b c : bool) : (impB (andB (impB a b) (andB (bnot b) (orB a c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A063_sat : ∃ a b c : bool, (andB (impB a b) (andB (bnot b) (orB a c))) = tt :=
  ⟨ff, ff, tt, rfl⟩

theorem A070 (a b : bool) : (impB (andB (impB a b) (impB b a)) (iffB a b)) = tt :=
  by cases a; cases b; refl
theorem A070_sat : ∃ a b : bool, (andB (impB a b) (impB b a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem A075 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot (andB a b))) = tt :=
  ⟨tt, ff, rfl⟩
theorem A075_joint : ∃ a b : bool, (andB (andB a (impB b a)) (andB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem A079 : ∃ a b c d : bool, (andB (impB a (andB b (andB c d))) (bnot (bnot a))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩
theorem A079_joint : ∃ a b c d : bool, (andB (impB a (andB b (andB c d))) (bnot a)) = tt :=
  ⟨ff, ff, ff, ff, rfl⟩

theorem A082 : ∃ a b c d : bool, (andB (andB a (andB (impB a b) (impB c d))) (bnot d)) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩
theorem A082_joint : ∃ a b c d : bool, (andB (andB a (andB (impB a b) (impB c d))) d) = tt :=
  ⟨tt, tt, ff, tt, rfl⟩

theorem A085 (a b : bool) : (impB (andB a (impB a (bnot b))) (bnot b)) = tt :=
  by cases a; cases b; refl
theorem A085_sat : ∃ a b : bool, (andB a (impB a (bnot b))) = tt :=
  ⟨tt, ff, rfl⟩

theorem A086 (a b c : bool) : (impB (andB (impB a b) (andB b (andB c (impB b a)))) a) = tt :=
  by cases a; cases b; cases c; refl
theorem A086_sat : ∃ a b c : bool, (andB (impB a b) (andB b (andB c (impB b a)))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A087 : ∃ a b c : bool, (andB (andB a (impB b c)) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem A087_joint : ∃ a b c : bool, (andB (andB a (impB b c)) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem A088 (a b c d : bool) : (impB (andB a (andB b (andB (impB (andB a b) c) (impB (andB a b) d)))) (andB c d)) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem A088_sat : ∃ a b c d : bool, (andB a (andB b (andB (impB (andB a b) c) (impB (andB a b) d)))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem A089 (a b c : bool) : (impB (andB a (andB b (impB (andB a b) c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A089_sat : ∃ a b c : bool, (andB a (andB b (impB (andB a b) c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A092 (a b c : bool) : (impB (andB a (andB (impB a b) (impB b c))) (andB b c)) = tt :=
  by cases a; cases b; cases c; refl
theorem A092_sat : ∃ a b c : bool, (andB a (andB (impB a b) (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A098 (a b c : bool) : (impB (andB a (andB b (impB b c))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A098_sat : ∃ a b c : bool, (andB a (andB b (impB b c))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A104 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem A104_joint : ∃ a b : bool, (andB (andB a (impB b a)) b) = tt :=
  ⟨tt, tt, rfl⟩

theorem A112 (a b c : bool) : (impB (andB a (andB (impB a (bnot b)) (impB c b))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem A112_sat : ∃ a b c : bool, (andB a (andB (impB a (bnot b)) (impB c b))) = tt :=
  ⟨tt, ff, ff, rfl⟩

theorem A122 (a b c : bool) : (impB (andB (bnot a) (andB (bnot b) (impB c (orB a b)))) (bnot c)) = tt :=
  by cases a; cases b; cases c; refl
theorem A122_sat : ∃ a b c : bool, (andB (bnot a) (andB (bnot b) (impB c (orB a b)))) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem A131 (a b c : bool) : (impB (andB a (andB (impB b c) (impB a b))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A131_sat : ∃ a b c : bool, (andB a (andB (impB b c) (impB a b))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A154 : ∃ a b c d : bool, (andB (andB a (andB b (impB (andB a c) d))) (bnot d)) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩
theorem A154_joint : ∃ a b c d : bool, (andB (andB a (andB b (impB (andB a c) d))) d) = tt :=
  ⟨tt, tt, ff, tt, rfl⟩

theorem A158 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem A158_joint : ∃ a b : bool, (andB (andB a (impB b a)) b) = tt :=
  ⟨tt, tt, rfl⟩

theorem A173 (a b c : bool) : (impB (andB a (andB (bnot b) (andB (impB b c) (impB a c)))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A173_sat : ∃ a b c : bool, (andB a (andB (bnot b) (andB (impB b c) (impB a c)))) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem A177 (a b c : bool) : (impB (andB (iffB a (orB b c)) (andB a (bnot b))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A177_sat : ∃ a b c : bool, (andB (iffB a (orB b c)) (andB a (bnot b))) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem A185 : ∃ a b : bool, (andB (andB a (impB b a)) (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩
theorem A185_joint : ∃ a b : bool, (andB (andB a (impB b a)) b) = tt :=
  ⟨tt, tt, rfl⟩

theorem A191 : ∃ a b c : bool, (andB (andB (impB a (orB b c)) a) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem A191_joint : ∃ a b c : bool, (andB (andB (impB a (orB b c)) a) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem A205 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem A205_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A215 : ∃ a b c d : bool, (andB (andB a (andB b (impB b (bnot c)))) (bnot (bnot d))) = tt :=
  ⟨tt, tt, ff, tt, rfl⟩
theorem A215_joint : ∃ a b c d : bool, (andB (andB a (andB b (impB b (bnot c)))) (bnot d)) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩

theorem A216 (a b : bool) : (impB (andB a (impB a b)) b) = tt :=
  by cases a; cases b; refl
theorem A216_sat : ∃ a b : bool, (andB a (impB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem A222 (a b c : bool) : (impB (andB a (andB (impB b c) (impB a b))) c) = tt :=
  by cases a; cases b; cases c; refl
theorem A222_sat : ∃ a b c : bool, (andB a (andB (impB b c) (impB a b))) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem A239 : ∃ a b c d : bool, (andB (andB a (andB b (impB b d))) (bnot (andB c d))) = tt :=
  ⟨tt, tt, ff, tt, rfl⟩
theorem A239_joint : ∃ a b c d : bool, (andB (andB a (andB b (impB b d))) (andB c d)) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem A244 : ∃ a b c : bool, (andB (andB a (impB a b)) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem A244_joint : ∃ a b c : bool, (andB (andB a (impB a b)) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M004 : ∃ a b c : bool, (andB (andB a (impB b c)) (bnot b)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem M004_joint : ∃ a b c : bool, (andB (andB a (impB b c)) b) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M007 : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M007_joint : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M011 : ∃ a b c : bool, (andB (andB a (andB b (impB c b))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M011_joint : ∃ a b c : bool, (andB (andB a (andB b (impB c b))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M016 : ∃ a b c : bool, (andB (andB a (impB a (bnot c))) (bnot b)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem M016_joint : ∃ a b c : bool, (andB (andB a (impB a (bnot c))) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M018 : ∃ a b c d : bool, (andB (andB (iffB a (orB b (orB c d))) (andB a (andB (bnot (andB b c)) (andB (bnot (andB b d)) (bnot (andB c d)))))) (bnot b)) = tt :=
  ⟨tt, ff, ff, tt, rfl⟩
theorem M018_joint : ∃ a b c d : bool, (andB (andB (iffB a (orB b (orB c d))) (andB a (andB (bnot (andB b c)) (andB (bnot (andB b d)) (bnot (andB c d)))))) b) = tt :=
  ⟨tt, tt, ff, ff, rfl⟩

theorem M021 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M021_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M025 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M025_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M026 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M026_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M027 : ∃ a b c : bool, (andB (andB (impB a (orB b c)) (andB a (bnot (andB b c)))) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M027_joint : ∃ a b c : bool, (andB (andB (impB a (orB b c)) (andB a (bnot (andB b c)))) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M028 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M028_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M030 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M030_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M034 : ∃ a b c : bool, (andB (andB (impB a b) (andB a (impB c b))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M034_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB a (impB c b))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M035 : ∃ a b c : bool, (andB (andB (impB a (orB b c)) a) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M035_joint : ∃ a b c : bool, (andB (andB (impB a (orB b c)) a) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M037 : ∃ a b c : bool, (andB (andB a (andB b (impB c (orB a b)))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M037_joint : ∃ a b c : bool, (andB (andB a (andB b (impB c (orB a b)))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M041 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB a (bnot c)) b)) (bnot c)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M041_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB a (bnot c)) b)) c) = tt :=
  ⟨ff, tt, tt, rfl⟩

theorem M042 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M042_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M050 : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) (andB a (bnot (andB b c)))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M050_joint : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) (andB a (bnot (andB b c)))) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem M052 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M052_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M053 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M053_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M056 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M056_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M057 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M057_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M059 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) (bnot a)) = tt :=
  ⟨ff, tt, tt, rfl⟩
theorem M059_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M061 : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M061_joint : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M065 : ∃ a b c : bool, (andB (andB a (andB (impB b c) c)) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M065_joint : ∃ a b c : bool, (andB (andB a (andB (impB b c) c)) b) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M069 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M069_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M077 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M077_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M078 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M078_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M080 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M080_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M083 : ∃ a b c d : bool, (andB (andB (iffB a (orB b (orB c d))) (andB a (andB (bnot (andB b c)) (andB (bnot (andB b d)) (bnot (andB c d)))))) (bnot c)) = tt :=
  ⟨tt, ff, ff, tt, rfl⟩
theorem M083_joint : ∃ a b c d : bool, (andB (andB (iffB a (orB b (orB c d))) (andB a (andB (bnot (andB b c)) (andB (bnot (andB b d)) (bnot (andB c d)))))) c) = tt :=
  ⟨tt, ff, tt, ff, rfl⟩

theorem M084 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M084_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M090 : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M090_joint : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M091 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M091_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M099 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M099_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M101 : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M101_joint : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M105 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M105_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M106 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M106_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M107 : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M107_joint : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M111 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB b (bnot c)) b)) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M111_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB b (bnot c)) b)) a) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M113 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M113_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M120 : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M120_joint : ∃ a b c : bool, (andB (andB (iffB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M125 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M125_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M130 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M130_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M134 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M134_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M138 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M138_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) a) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M141 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M141_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M145 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M145_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M146 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M146_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M149 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) (bnot a)) = tt :=
  ⟨ff, tt, tt, rfl⟩
theorem M149_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M150 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M150_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) a) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M151 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M151_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M152 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M152_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M156 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M156_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M157 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M157_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M161 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M161_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M163 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M163_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M165 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M165_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M171 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M171_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M174 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) (bnot c)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M174_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) c) = tt :=
  ⟨ff, tt, tt, rfl⟩

theorem M178 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M178_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M180 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M180_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M181 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) (bnot a)) = tt :=
  ⟨ff, tt, tt, rfl⟩
theorem M181_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) (andB b c)) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M182 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M182_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M186 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M186_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M187 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M187_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M189 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M189_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M192 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M192_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M197 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M197_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M201 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M201_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M202 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M202_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M204 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M204_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M206 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) c) (bnot a)) = tt :=
  ⟨ff, ff, tt, rfl⟩
theorem M206_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) c) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M208 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M208_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M214 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M214_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M217 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M217_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M219 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M219_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M221 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M221_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M223 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M223_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M224 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M224_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M225 : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) (bnot b)) = tt :=
  ⟨tt, ff, tt, rfl⟩
theorem M225_joint : ∃ a b c : bool, (andB (andB (iffB a (orB b c)) a) b) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem M226 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M226_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M227 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M227_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M228 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M228_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M229 : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem M229_joint : ∃ a b c : bool, (andB (andB (impB a (andB b c)) b) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M230 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M230_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M233 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M233_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M235 : ∃ a b c : bool, (andB (andB (iffB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M235_joint : ∃ a b c : bool, (andB (andB (iffB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M237 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M237_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M240 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M240_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M242 : ∃ a b c : bool, (andB (andB (impB a b) a) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M242_joint : ∃ a b c : bool, (andB (andB (impB a b) a) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem M243 : ∃ a b c : bool, (andB (andB a b) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem M243_joint : ∃ a b c : bool, (andB (andB a b) c) = tt :=
  ⟨tt, tt, tt, rfl⟩
end Grid

namespace Grid

theorem E001 : ∃ a b : bool, (andB (andB a b) (bnot (bnot b))) = tt :=
  ⟨tt, tt, rfl⟩

theorem E002 : ∃ a b : bool, (andB (iffB a b) (bnot (andB a b))) = tt :=
  ⟨ff, ff, rfl⟩
theorem E002_joint : ∃ a b : bool, (andB (iffB a b) (andB a b)) = tt :=
  ⟨tt, tt, rfl⟩

theorem E009 (a b : bool) : (impB (andB a b) a) = tt :=
  by cases a; cases b; refl
theorem E009_sat : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem E018 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E018_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E019 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem E019_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E020 (a b : bool) : (impB (andB (impB a b) a) b) = tt :=
  by cases a; cases b; refl
theorem E020_sat : ∃ a b : bool, (andB (impB a b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E022 (a b : bool) : (impB (andB a b) a) = tt :=
  by cases a; cases b; refl
theorem E022_sat : ∃ a b : bool, (andB a b) = tt :=
  ⟨tt, tt, rfl⟩

theorem E023 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E023_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E024 : ∃ a b c : bool, (andB (andB (andB a b) (andB (impB c a) (impB c b))) (bnot c)) = tt :=
  ⟨tt, tt, ff, rfl⟩
theorem E024_joint : ∃ a b c : bool, (andB (andB (andB a b) (andB (impB c a) (impB c b))) c) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E025 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E025_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E027 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E027_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E029 : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E029_joint : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) b) = tt :=
  ⟨ff, tt, rfl⟩

theorem E030 : ∃ a b : bool, (andB (impB a b) (bnot (impB b a))) = tt :=
  ⟨ff, tt, rfl⟩
theorem E030_joint : ∃ a b : bool, (andB (impB a b) (impB b a)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E031 (a b c : bool) : (impB (andB (impB a b) (andB (impB b c) (bnot c))) (bnot a)) = tt :=
  by cases a; cases b; cases c; refl
theorem E031_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB b c) (bnot c))) = tt :=
  ⟨ff, ff, ff, rfl⟩

theorem E032 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E032_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E034 (a b c : bool) : (impB (andB (impB a b) (andB (impB a c) a)) (andB b c)) = tt :=
  by cases a; cases b; cases c; refl
theorem E034_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB a c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E040 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB a c) (andB b c))) (bnot a)) = tt :=
  ⟨ff, tt, tt, rfl⟩
theorem E040_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB a c) (andB b c))) a) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E051 (a b c : bool) : (impB (andB a (andB b c)) (andB a c)) = tt :=
  by cases a; cases b; cases c; refl
theorem E051_sat : ∃ a b c : bool, (andB a (andB b c)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E059 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E059_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E063 : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) (bnot (bnot b))) = tt :=
  ⟨ff, tt, rfl⟩
theorem E063_joint : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E070 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E070_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E074 (a b c : bool) : (impB (andB (impB a b) (andB (impB b c) a)) c) = tt :=
  by cases a; cases b; cases c; refl
theorem E074_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB b c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E075 : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) (bnot (bnot b))) = tt :=
  ⟨ff, tt, rfl⟩
theorem E075_joint : ∃ a b : bool, (andB (andB (impB a b) (bnot a)) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E077 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E077_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E082 (a b : bool) : (impB (andB (impB a b) (andB (impB b a) a)) b) = tt :=
  by cases a; cases b; refl
theorem E082_sat : ∃ a b : bool, (andB (impB a b) (andB (impB b a) a)) = tt :=
  ⟨tt, tt, rfl⟩

theorem E083 : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E083_joint : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E084 (a b : bool) : (impB (andB (impB a b) a) b) = tt :=
  by cases a; cases b; refl
theorem E084_sat : ∃ a b : bool, (andB (impB a b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E085 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E085_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E088 (a b : bool) : (impB (andB (impB a b) a) b) = tt :=
  by cases a; cases b; refl
theorem E088_sat : ∃ a b : bool, (andB (impB a b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E089 (a b c : bool) : (impB (andB (impB a b) (andB (impB b c) a)) c) = tt :=
  by cases a; cases b; cases c; refl
theorem E089_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB b c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E091 (a b c : bool) : (impB (andB (impB a b) (andB (impB b c) a)) c) = tt :=
  by cases a; cases b; cases c; refl
theorem E091_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB b c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E093 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem E093_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E098 (a b c : bool) : (impB (andB (impB a b) (andB (impB b c) a)) (andB b c)) = tt :=
  by cases a; cases b; cases c; refl
theorem E098_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB b c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E110 (a b : bool) : (impB (andB a (bnot b)) (andB a (bnot b))) = tt :=
  by cases a; cases b; refl
theorem E110_sat : ∃ a b : bool, (andB a (bnot b)) = tt :=
  ⟨tt, ff, rfl⟩

theorem E112 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem E112_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E114 (a b c : bool) : (impB (andB (impB a b) (andB (impB a c) a)) (andB b c)) = tt :=
  by cases a; cases b; cases c; refl
theorem E114_sat : ∃ a b c : bool, (andB (impB a b) (andB (impB a c) a)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E120 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem E120_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) a) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem E146 : ∃ a b c : bool, (andB (andB (impB (andB a b) c) a) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem E146_joint : ∃ a b c : bool, (andB (andB (impB (andB a b) c) a) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem E147 (a b c : bool) : (impB (andB (impB (andB a b) c) (andB a b)) c) = tt :=
  by cases a; cases b; cases c; refl
theorem E147_sat : ∃ a b c : bool, (andB (impB (andB a b) c) (andB a b)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E150 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E150_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E151 : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E151_joint : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E152 : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E152_joint : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E154 : ∃ a b c : bool, (andB (andB (impB (andB a b) c) a) (bnot c)) = tt :=
  ⟨tt, ff, ff, rfl⟩
theorem E154_joint : ∃ a b c : bool, (andB (andB (impB (andB a b) c) a) c) = tt :=
  ⟨tt, ff, tt, rfl⟩

theorem E157 (a b : bool) : (impB (andB (impB a b) (bnot b)) (bnot a)) = tt :=
  by cases a; cases b; refl
theorem E157_sat : ∃ a b : bool, (andB (impB a b) (bnot b)) = tt :=
  ⟨ff, ff, rfl⟩

theorem E164 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E164_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E171 (a b : bool) : (impB (andB (impB a b) a) b) = tt :=
  by cases a; cases b; refl
theorem E171_sat : ∃ a b : bool, (andB (impB a b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E176 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E176_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E194 (a b c : bool) : (impB (andB (impB (andB a b) c) (andB a b)) c) = tt :=
  by cases a; cases b; cases c; refl
theorem E194_sat : ∃ a b c : bool, (andB (impB (andB a b) c) (andB a b)) = tt :=
  ⟨tt, tt, tt, rfl⟩

theorem E201 : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E201_joint : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E203 : ∃ a b : bool, (andB (andB (impB a b) b) (bnot a)) = tt :=
  ⟨ff, tt, rfl⟩
theorem E203_joint : ∃ a b : bool, (andB (andB (impB a b) b) a) = tt :=
  ⟨tt, tt, rfl⟩

theorem E204 : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) (bnot a)) = tt :=
  ⟨ff, tt, ff, rfl⟩
theorem E204_joint : ∃ a b c : bool, (andB (andB (impB a b) (andB (impB c b) b)) a) = tt :=
  ⟨tt, tt, ff, rfl⟩

theorem E209 (a b c d : bool) : (impB (andB (impB a b) (andB (impB (andB b c) d) (andB a c))) d) = tt :=
  by cases a; cases b; cases c; cases d; refl
theorem E209_sat : ∃ a b c d : bool, (andB (impB a b) (andB (impB (andB b c) d) (andB a c))) = tt :=
  ⟨tt, tt, tt, tt, rfl⟩

theorem E216 : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) (bnot a)) = tt :=
  ⟨ff, ff, rfl⟩
theorem E216_joint : ∃ a b : bool, (andB (andB (impB a b) (impB b a)) a) = tt :=
  ⟨tt, tt, rfl⟩
end Grid

namespace Measure
open Grid Tension

theorem E001_read : Reads (λ z : bool × bool, (andB z.1 z.2)) (λ z : bool × bool, (impB (andB z.1 z.2) (bnot z.2)) = tt) :=
  ⟨λ w, (cond w ff tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E002_loss_base : Clash (λ z : bool × bool, (iffB z.1 z.2)) (λ z : bool × bool, (impB (iffB z.1 z.2) (andB z.1 z.2)) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E002_read : Reads (λ z : bool × bool, ((iffB z.1 z.2), z.1)) (λ z : bool × bool, (impB (iffB z.1 z.2) (andB z.1 z.2)) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E009_read : Reads (λ z : bool × bool, (andB z.1 z.2)) (λ z : bool × bool, (impB (andB z.1 z.2) z.1) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S001_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem A001_loss_b : Clash (λ z : bool × bool, ((impB z.1 z.2), z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (bnot z.1)) = tt) :=
  ⟨(ff, tt), (tt, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S002_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A002_loss_a : Clash (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.1)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E018_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E019_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E020_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.1) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S003_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E022_read : Reads (λ z : bool × bool, (andB z.1 z.2)) (λ z : bool × bool, (impB (andB z.1 z.2) z.1) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E023_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M004_loss_ac : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.2.1 z.2.2)), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.2.1 z.2.2)) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S005_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A005_loss_ab : Clash (λ z : bool × bool × bool, ((impB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (impB z.1 z.2.1) (impB z.1 z.2.2)) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E024_loss_ab : Clash (λ z : bool × bool × bool, ((andB (andB z.1 z.2.1) (andB (impB z.2.2 z.1) (impB z.2.2 z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (andB z.1 z.2.1) (andB (impB z.2.2 z.1) (impB z.2.2 z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S006_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) (iffB z.1 z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem A006_loss_base : Clash (λ z : bool × bool, (impB z.1 z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (iffB z.1 z.2)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem A006_loss_a : Clash (λ z : bool × bool, ((impB z.1 z.2), z.1)) (λ z : bool × bool, (impB (impB z.1 z.2) (iffB z.1 z.2)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem A006_loss_b : Clash (λ z : bool × bool, ((impB z.1 z.2), z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (iffB z.1 z.2)) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem A006_read : Reads (λ z : bool × bool, ((impB z.1 z.2), (z.1, z.2))) (λ z : bool × bool, (impB (impB z.1 z.2) (iffB z.1 z.2)) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2.1 tt (cond w.2.2 ff tt)) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E025_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M007_loss_ac : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 z.2.2)) z.1), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) z.1) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E027_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S008_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB z.1 (bnot z.2.2)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB z.1 (bnot z.2.2))) (andB z.2.1 (bnot z.2.2))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E029_loss_a : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) (bnot z.1)), z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.1)) z.2) = tt) :=
  ⟨(ff, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E030_loss_base : Clash (λ z : bool × bool, (impB z.1 z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (impB z.2 z.1)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E030_loss_a : Clash (λ z : bool × bool, ((impB z.1 z.2), z.1)) (λ z : bool × bool, (impB (impB z.1 z.2) (impB z.2 z.1)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E030_loss_b : Clash (λ z : bool × bool, ((impB z.1 z.2), z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (impB z.2 z.1)) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E030_read : Reads (λ z : bool × bool, ((impB z.1 z.2), (z.1, z.2))) (λ z : bool × bool, (impB (impB z.1 z.2) (impB z.2 z.1)) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2.1 tt (cond w.2.2 ff tt)) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S009_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S010_read : Reads (λ z : bool × bool, (impB z.1 z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (bnot (andB z.1 (bnot z.2)))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem A010_loss_b : Clash (λ z : bool × bool, ((impB z.1 z.2), z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (bnot z.1)) = tt) :=
  ⟨(ff, tt), (tt, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E031_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) (bnot z.2.2)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) (bnot z.2.2))) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E032_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M011_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.2.2 z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.2 z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S012_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E034_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) z.1)) (andB z.2.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S013_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A013_loss_a : Clash (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.1)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S014_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A014_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S015_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M016_loss_ac : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 (bnot z.2.2))), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 (bnot z.2.2))) z.2.1) = tt) :=
  ⟨(tt, (tt, ff)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E040_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) (andB z.2.1 z.2.2))), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) (andB z.2.1 z.2.2))) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S017_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A017_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M018_loss_base : Clash (λ z : bool × bool × bool × bool, (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2))))))) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.1) = tt) :=
  ⟨(tt, (tt, (ff, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M018_loss_a : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.1)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.1) = tt) :=
  ⟨(tt, (tt, (ff, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M018_loss_c : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.2.2.1)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.1) = tt) :=
  ⟨(tt, (tt, (ff, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M018_loss_d : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.2.2.2)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.1) = tt) :=
  ⟨(tt, (tt, (ff, ff))), (tt, (ff, (tt, ff))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M018_read : Reads (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), (z.2.2.1, z.2.2.2))) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2.1 ff (cond w.2.2 ff tt)) tt) = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem S019_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S020_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E051_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 z.2.2)) (andB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M021_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S022_loss_ab : Clash (λ z : bool × bool × bool, ((impB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (impB z.1 z.2.1) (impB z.2.2 z.2.1)) = tt) :=
  ⟨(ff, (ff, ff)), (ff, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A022_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.2 z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.2 z.1)) (impB z.2.2 z.2.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S023_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A023_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S024_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M025_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M026_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M027_loss_base : Clash (λ z : bool × bool × bool, (andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2))))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))) z.2.1) = tt) :=
  ⟨(tt, (tt, ff)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M027_read : Reads (λ z : bool × bool × bool, ((andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))), z.2.2)) (λ z : bool × bool × bool, (impB (andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))) z.2.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 ff tt) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M028_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E059_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S029_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 (bnot z.2.2))))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 (bnot z.2.2)))) (bnot z.2.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M030_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S031_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A031_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.1 z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.1 z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S032_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S033_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M034_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB z.1 (impB z.2.2 z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB z.1 (impB z.2.2 z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E063_loss_a : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) (bnot z.1)), z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.1)) (bnot z.2)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M035_loss_ac : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (orB z.2.1 z.2.2)) z.1), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (orB z.2.1 z.2.2)) z.1) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S036_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.2 (bnot z.2.1)) z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 (bnot z.2.1)) z.2.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M037_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.2.2 (orB z.1 z.2.1)))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.2 (orB z.1 z.2.1)))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S038_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 (andB z.2.1 z.2.2)) (bnot z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) (bnot z.2.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S039_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 (andB z.1 z.2)) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A039_read : Reads (λ z : bool × bool, (andB z.1 (impB z.1 z.2))) (λ z : bool × bool, (impB (andB z.1 (impB z.1 z.2)) (andB z.1 z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S040_loss_a : Clash (λ z : bool × bool, ((bnot z.1), z.1)) (λ z : bool × bool, (impB (bnot z.1) z.2) = tt) :=
  ⟨(ff, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A040_read : Reads (λ z : bool × bool, (andB (bnot z.1) (orB z.1 z.2))) (λ z : bool × bool, (impB (andB (bnot z.1) (orB z.1 z.2)) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M041_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.1 (bnot z.2.2)) z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.1 (bnot z.2.2)) z.2.1)) z.2.2) = tt) :=
  ⟨(ff, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M042_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S043_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S044_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem A044_loss_b : Clash (λ z : bool × bool, ((impB z.1 z.2), z.2)) (λ z : bool × bool, (impB (impB z.1 z.2) (bnot z.1)) = tt) :=
  ⟨(ff, tt), (tt, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S045_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 (bnot z.2.1)) (andB z.2.1 (impB z.2.2 z.1)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (bnot z.2.1)) (andB z.2.1 (impB z.2.2 z.1))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S046_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S047_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E070_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S048_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S049_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M050_loss_base : Clash (λ z : bool × bool × bool, (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2))))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M050_read : Reads (λ z : bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))), z.2.1)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot (andB z.2.1 z.2.2)))) z.2.2) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 ff tt) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E074_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1)) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E075_loss_a : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) (bnot z.1)), z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.1)) (bnot z.2)) = tt) :=
  ⟨(ff, ff), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E077_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S051_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M052_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M053_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S054_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (bnot z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (bnot z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S055_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M056_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M057_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E082_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (andB (impB z.2 z.1) z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (andB (impB z.2 z.1) z.1)) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S058_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E083_loss_base : Clash (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E083_read : Reads (λ z : bool × bool, ((andB (impB z.1 z.2) (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M059_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S060_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A060_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2 z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2 z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E084_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.1) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E085_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M061_loss_ac : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 z.2.2)) z.1), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) z.1) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S062_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.2 (bnot z.2.1)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.2 (bnot z.2.1))) (impB z.1 (bnot z.2.2))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S063_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (bnot z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (bnot z.2.1)) z.2.2) = tt) :=
  ⟨(ff, (ff, tt)), (ff, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A063_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (bnot z.2.1) (orB z.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (bnot z.2.1) (orB z.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S064_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E088_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.1) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M065_loss_ac : Clash (λ z : bool × bool × bool, ((andB z.1 (andB (impB z.2.1 z.2.2) z.2.2)), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.2.1 z.2.2) z.2.2)) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S066_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2))) (bnot (impB z.1 (bnot z.2.2)))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E089_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1)) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E091_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1)) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S067_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E093_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S068_read : Reads (λ z : bool × bool, (andB z.1 z.2)) (λ z : bool × bool, (impB (andB z.1 z.2) (bnot (impB z.1 (bnot z.2)))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M069_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S070_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (impB z.2.1 z.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.1)) z.2.2) = tt) :=
  ⟨(ff, (ff, tt)), (ff, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A070_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) (iffB z.1 z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S071_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S072_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.1) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S073_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S074_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S075_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 (andB z.1 z.2)) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A075_loss_base : Clash (λ z : bool × bool, (andB z.1 (impB z.2 z.1))) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) (andB z.1 z.2)) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem A075_read : Reads (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) (andB z.1 z.2)) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E098_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2) z.1)) (andB z.2.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S076_loss_a : Clash (λ z : bool × bool × bool, (z.1, z.1)) (λ z : bool × bool × bool, (impB z.1 (andB z.2.1 z.2.2)) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M077_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M078_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S079_read : Reads (λ z : bool × bool × bool × bool, (andB (impB z.1 (andB z.2.1 (andB z.2.2.1 z.2.2.2))) (bnot z.2.2.1))) (λ z : bool × bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 (andB z.2.2.1 z.2.2.2))) (bnot z.2.2.1)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem A079_loss_bcd : Clash (λ z : bool × bool × bool × bool, ((impB z.1 (andB z.2.1 (andB z.2.2.1 z.2.2.2))), (z.2.1, (z.2.2.1, z.2.2.2)))) (λ z : bool × bool × bool × bool, (impB (impB z.1 (andB z.2.1 (andB z.2.2.1 z.2.2.2))) (bnot z.1)) = tt) :=
  ⟨(ff, (tt, (tt, tt))), (tt, (tt, (tt, tt))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M080_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S081_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S082_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2.1) (impB z.2.2.1 z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2.1) (impB z.2.2.1 z.2.2.2)))) z.2.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem A082_loss_abc : Clash (λ z : bool × bool × bool × bool, ((andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2.1 z.2.2.2))), (z.1, (z.2.1, z.2.2.1)))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2.1 z.2.2.2))) z.2.2.2) = tt) :=
  ⟨(tt, (tt, (ff, tt))), (tt, (tt, (ff, ff))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M083_loss_base : Clash (λ z : bool × bool × bool × bool, (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2))))))) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.2.1) = tt) :=
  ⟨(tt, (ff, (tt, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M083_loss_a : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.1)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.2.1) = tt) :=
  ⟨(tt, (ff, (tt, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M083_loss_b : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.2.1)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.2.1) = tt) :=
  ⟨(tt, (ff, (tt, ff))), (tt, (ff, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M083_loss_d : Clash (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), z.2.2.2)) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.2.1) = tt) :=
  ⟨(tt, (ff, (tt, ff))), (tt, (tt, (ff, ff))), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M083_read : Reads (λ z : bool × bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))), (z.2.1, z.2.2.2))) (λ z : bool × bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 (orB z.2.2.1 z.2.2.2))) (andB z.1 (andB (bnot (andB z.2.1 z.2.2.1)) (andB (bnot (andB z.2.1 z.2.2.2)) (bnot (andB z.2.2.1 z.2.2.2)))))) z.2.2.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2.1 ff (cond w.2.2 ff tt)) tt) = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem M084_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S085_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 (bnot z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 (bnot z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A085_read : Reads (λ z : bool × bool, (andB z.1 (impB z.1 (bnot z.2)))) (λ z : bool × bool, (impB (andB z.1 (impB z.1 (bnot z.2))) (bnot z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S086_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB z.2.1 z.2.2)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB z.2.1 z.2.2)) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A086_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB z.2.1 (andB z.2.2 (impB z.2.1 z.1))))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB z.2.1 (andB z.2.2 (impB z.2.1 z.1)))) z.1) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S087_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A087_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.2.1 z.2.2)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.2.1 z.2.2)) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S088_loss_ab : Clash (λ z : bool × bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool × bool, (impB (andB z.1 z.2.1) (andB z.2.2.1 z.2.2.2)) = tt) :=
  ⟨(tt, (tt, (tt, tt))), (tt, (tt, (ff, ff))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A088_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB z.2.1 (andB (impB (andB z.1 z.2.1) z.2.2.1) (impB (andB z.1 z.2.1) z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (andB (impB (andB z.1 z.2.1) z.2.2.1) (impB (andB z.1 z.2.1) z.2.2.2)))) (andB z.2.2.1 z.2.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem E110_read : Reads (λ z : bool × bool, (andB z.1 (bnot z.2))) (λ z : bool × bool, (impB (andB z.1 (bnot z.2)) (andB z.1 (bnot z.2))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E112_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S089_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A089_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M090_loss_base : Clash (λ z : bool × bool × bool, (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M090_read : Reads (λ z : bool × bool × bool, ((andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1), z.2.2)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M091_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S092_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) (andB z.2.1 z.2.2)) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A092_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (andB z.2.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E114_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) z.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.1 z.2.2) z.1)) (andB z.2.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S094_read : Reads (λ z : bool × bool, (andB (impB z.2 (bnot z.1)) z.1)) (λ z : bool × bool, (impB (andB (impB z.2 (bnot z.1)) z.1) (bnot z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S096_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S097_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S098_loss_abc : Clash (λ z : bool × bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.2.1 z.2.2.1))), (z.1, (z.2.1, z.2.2.1)))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2.1))) z.2.2.2) = tt) :=
  ⟨(tt, (tt, (tt, tt))), (tt, (tt, (tt, ff))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A098_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E120_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)) z.1) = tt) :=
  ⟨(tt, (tt, ff)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M099_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S100_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB z.2.2.1 (andB (impB z.1 z.2.1) (impB z.2.2.1 z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.2.1 (andB (impB z.1 z.2.1) (impB z.2.2.1 z.2.2.2)))) (andB z.2.1 z.2.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem M101_loss_base : Clash (λ z : bool × bool × bool, (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M101_read : Reads (λ z : bool × bool × bool, ((andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1), z.2.2)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S103_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) (andB (bnot (andB z.1 (bnot z.2))) (bnot (andB z.2 (bnot z.1))))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S104_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A104_loss_a : Clash (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.1)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M105_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M106_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M107_loss_base : Clash (λ z : bool × bool × bool, (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M107_read : Reads (λ z : bool × bool × bool, ((andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1), z.2.2)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S109_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S110_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2))) (andB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M111_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.1 (bnot z.2.2)) z.2.1)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.1 (bnot z.2.2)) z.2.1)) z.1) = tt) :=
  ⟨(tt, (tt, ff)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S112_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 (bnot z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 (bnot z.2.1))) (bnot z.2.2)) = tt) :=
  ⟨(tt, (ff, ff)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A112_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 (bnot z.2.1)) (impB z.2.2 z.2.1)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 (bnot z.2.1)) (impB z.2.2 z.2.1))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M113_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S114_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S116_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S118_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M120_loss_base : Clash (λ z : bool × bool × bool, (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
theorem M120_read : Reads (λ z : bool × bool × bool, ((andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1), z.2.2)) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S122_loss_ab : Clash (λ z : bool × bool × bool, ((andB (bnot z.1) (bnot z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (bnot z.1) (bnot z.2.1)) (bnot z.2.2)) = tt) :=
  ⟨(ff, (ff, ff)), (ff, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A122_read : Reads (λ z : bool × bool × bool, (andB (bnot z.1) (andB (bnot z.2.1) (impB z.2.2 (orB z.1 z.2.1))))) (λ z : bool × bool × bool, (impB (andB (bnot z.1) (andB (bnot z.2.1) (impB z.2.2 (orB z.1 z.2.1)))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E146_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB (andB z.1 z.2.1) z.2.2) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB (andB z.1 z.2.1) z.2.2) z.1) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E147_read : Reads (λ z : bool × bool × bool, (andB (impB (andB z.1 z.2.1) z.2.2) (andB z.1 z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB (andB z.1 z.2.1) z.2.2) (andB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S123_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S124_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M125_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S126_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB z.2.2 (bnot z.2.1)) z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 (bnot z.2.1)) z.2.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S127_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S128_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S129_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M130_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E150_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E151_loss_base : Clash (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E151_read : Reads (λ z : bool × bool, ((andB (impB z.1 z.2) (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S131_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.2.1 z.2.2)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.2.1 z.2.2)) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A131_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 z.2.1)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 z.2.1))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S132_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S133_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB z.2.2 (bnot z.1))))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.2 (bnot z.1)))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M134_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S135_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 (bnot z.2.2)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 (bnot z.2.2))) (impB z.1 (bnot z.2.2))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E152_loss_base : Clash (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E152_read : Reads (λ z : bool × bool, ((andB (impB z.1 z.2) (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S136_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E154_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB (andB z.1 z.2.1) z.2.2) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB (andB z.1 z.2.1) z.2.2) z.1) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S137_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M138_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)) z.1) = tt) :=
  ⟨(tt, (tt, ff)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S139_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) (andB (impB (bnot z.2) (bnot z.1)) (impB (bnot z.1) (bnot z.2)))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S140_loss_c : Clash (λ z : bool × bool × bool, (z.2.2, z.2.2)) (λ z : bool × bool × bool, (impB z.2.2 (impB z.1 z.2.1)) = tt) :=
  ⟨(ff, (ff, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E157_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M141_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S142_read : Reads (λ z : bool × bool × bool, (impB z.1 (andB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (impB z.1 (andB z.2.1 z.2.2)) (andB (impB (bnot z.2.1) (bnot z.1)) (impB (bnot z.2.2) (bnot z.1)))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S143_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M145_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M146_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S148_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M149_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M150_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)) z.1) = tt) :=
  ⟨(tt, (tt, ff)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M151_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M152_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S154_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB z.2.1 (andB (impB z.2.1 z.2.2.1) (impB (andB z.1 z.2.2.1) z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (andB (impB z.2.1 z.2.2.1) (impB (andB z.1 z.2.2.1) z.2.2.2)))) z.2.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem A154_loss_abc : Clash (λ z : bool × bool × bool × bool, ((andB z.1 (andB z.2.1 (impB (andB z.1 z.2.2.1) z.2.2.2))), (z.1, (z.2.1, z.2.2.1)))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.2.1) z.2.2.2))) z.2.2.2) = tt) :=
  ⟨(tt, (tt, (ff, tt))), (tt, (tt, (ff, ff))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S155_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M156_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M157_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S158_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A158_loss_a : Clash (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.1)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S159_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E164_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S160_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M161_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S162_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M163_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S164_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 (bnot z.2)) = tt) :=
  ⟨(tt, ff), (tt, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M165_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S167_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E171_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) z.1)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.1) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E176_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S168_read : Reads (λ z : bool × bool, (impB (bnot z.2) (bnot z.1))) (λ z : bool × bool, (impB (impB (bnot z.2) (bnot z.1)) (impB z.1 z.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S169_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M171_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S172_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (bnot z.2.1) (impB z.2.2 z.2.1)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (bnot z.2.1) (impB z.2.2 z.2.1))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S173_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (andB (bnot z.2.1) (impB z.2.1 z.2.2))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (bnot z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A173_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (bnot z.2.1) (andB (impB z.2.1 z.2.2) (impB z.1 z.2.2))))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (bnot z.2.1) (andB (impB z.2.1 z.2.2) (impB z.1 z.2.2)))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M174_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)) z.2.2) = tt) :=
  ⟨(ff, (tt, tt)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S176_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S177_read : Reads (λ z : bool × bool × bool, (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB (bnot (andB z.2.1 z.2.2)) (andB z.1 (bnot z.2.1))))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB (bnot (andB z.2.1 z.2.2)) (andB z.1 (bnot z.2.1)))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A177_read : Reads (λ z : bool × bool × bool, (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot z.2.1)))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot z.2.1))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M178_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S179_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E194_read : Reads (λ z : bool × bool × bool, (andB (impB (andB z.1 z.2.1) z.2.2) (andB z.1 z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB (andB z.1 z.2.1) z.2.2) (andB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M180_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M181_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) (andB z.2.1 z.2.2)) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M182_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S185_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A185_loss_a : Clash (λ z : bool × bool, ((andB z.1 (impB z.2 z.1)), z.1)) (λ z : bool × bool, (impB (andB z.1 (impB z.2 z.1)) z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M186_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M187_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M189_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S191_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot z.2.2)))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (orB z.2.1 z.2.2)) (andB z.1 (bnot z.2.2))) z.2.1) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A191_loss_ac : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (orB z.2.1 z.2.2)) z.1), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (orB z.2.1 z.2.2)) z.1) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M192_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S193_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E201_loss_base : Clash (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E201_read : Reads (λ z : bool × bool, ((andB (impB z.1 z.2) (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem S194_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S195_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB (andB z.1 z.2.1) z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem E203_loss_b : Clash (λ z : bool × bool, ((andB (impB z.1 z.2) z.2), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) z.2) z.1) = tt) :=
  ⟨(tt, tt), (ff, tt), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E204_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB z.2.2 z.2.1) z.2.1)) z.1) = tt) :=
  ⟨(tt, (tt, ff)), (ff, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S196_read : Reads (λ z : bool × bool, (andB (impB z.1 z.2) (bnot z.2))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (bnot z.2)) (bnot z.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M197_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S198_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S199_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 (bnot z.2.1))), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 (bnot z.2.1))) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S200_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M201_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M202_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S203_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M204_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem E209_read : Reads (λ z : bool × bool × bool × bool, (andB (impB z.1 z.2.1) (andB (impB (andB z.2.1 z.2.2.1) z.2.2.2) (andB z.1 z.2.2.1)))) (λ z : bool × bool × bool × bool, (impB (andB (impB z.1 z.2.1) (andB (impB (andB z.2.1 z.2.2.1) z.2.2.2) (andB z.1 z.2.2.1))) z.2.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem S205_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A205_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M206_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) z.2.2), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) z.2.2) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S207_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M208_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S209_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2 (bnot z.2.1))))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.2 (bnot z.2.1)))) (bnot z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S211_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S212_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2.1) (impB z.2.2.1 z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (andB (impB z.2.1 z.2.2.1) (impB z.2.2.1 z.2.2.2)))) z.2.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem S213_read : Reads (λ z : bool × bool × bool, (andB (impB z.2.2 z.1) (iffB z.1 z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.2.2 z.1) (iffB z.1 z.2.1)) (impB z.2.2 z.2.1)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M214_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S215_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB z.2.1 (andB (impB z.2.1 (bnot z.2.2.1)) (impB (andB z.1 z.2.2.2) z.2.2.1))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (andB (impB z.2.1 (bnot z.2.2.1)) (impB (andB z.1 z.2.2.2) z.2.2.1)))) (bnot z.2.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem A215_loss_abc : Clash (λ z : bool × bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.2.1 (bnot z.2.2.1)))), (z.1, (z.2.1, z.2.2.1)))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 (bnot z.2.2.1)))) (bnot z.2.2.2)) = tt) :=
  ⟨(tt, (tt, (ff, ff))), (tt, (tt, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S216_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A216_read : Reads (λ z : bool × bool, (andB z.1 (impB z.1 z.2))) (λ z : bool × bool, (impB (andB z.1 (impB z.1 z.2)) z.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem E216_loss_base : Clash (λ z : bool × bool, (andB (impB z.1 z.2) (impB z.2 z.1))) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨(tt, tt), (ff, ff), rfl, rfl, λ h, bool.no_confusion h⟩
theorem E216_read : Reads (λ z : bool × bool, ((andB (impB z.1 z.2) (impB z.2 z.1)), z.2)) (λ z : bool × bool, (impB (andB (impB z.1 z.2) (impB z.2 z.1)) z.1) = tt) :=
  ⟨λ w, (cond w.1 (cond w.2 tt ff) tt) = tt, by { intro z, cases z with a b, cases a; cases b; exact iff.rfl }⟩

theorem M217_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S218_loss_a : Clash (λ z : bool × bool, (z.1, z.1)) (λ z : bool × bool, (impB z.1 z.2) = tt) :=
  ⟨(tt, tt), (tt, ff), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M219_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S220_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M221_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S222_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.2.1 z.2.2)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.2.1 z.2.2)) z.2.2) = tt) :=
  ⟨(tt, (ff, tt)), (tt, (ff, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem A222_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 z.2.1)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.2.1 z.2.2) (impB z.1 z.2.1))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M223_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M224_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M225_loss_ac : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 (orB z.2.1 z.2.2)) z.1), (z.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 (orB z.2.1 z.2.2)) z.1) z.2.1) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (ff, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M226_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M227_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M228_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M229_loss_bc : Clash (λ z : bool × bool × bool, ((andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1), (z.2.1, z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 (andB z.2.1 z.2.2)) z.2.1) z.1) = tt) :=
  ⟨(tt, (tt, tt)), (ff, (tt, tt)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M230_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S231_read : Reads (λ z : bool × bool × bool, (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)) (impB z.1 z.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S232_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M233_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S234_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M235_loss_ab : Clash (λ z : bool × bool × bool, ((andB (iffB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (iffB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S236_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M237_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S238_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem S239_read : Reads (λ z : bool × bool × bool × bool, (andB z.1 (andB z.2.1 (andB (impB z.1 z.2.2.1) (impB z.2.1 z.2.2.2))))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (andB (impB z.1 z.2.2.1) (impB z.2.1 z.2.2.2)))) (andB z.2.2.1 z.2.2.2)) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b z, cases z with c d, cases a; cases b; cases c; cases d; exact iff.rfl }⟩

theorem A239_loss_abd : Clash (λ z : bool × bool × bool × bool, ((andB z.1 (andB z.2.1 (impB z.2.1 z.2.2.2))), (z.1, (z.2.1, z.2.2.2)))) (λ z : bool × bool × bool × bool, (impB (andB z.1 (andB z.2.1 (impB z.2.1 z.2.2.2))) (andB z.2.2.1 z.2.2.2)) = tt) :=
  ⟨(tt, (tt, (tt, tt))), (tt, (tt, (ff, tt))), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M240_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S241_read : Reads (λ z : bool × bool × bool, (impB z.1 (andB z.2.1 z.2.2))) (λ z : bool × bool × bool, (impB (impB z.1 (andB z.2.1 z.2.2)) (impB (orB (bnot z.2.1) (bnot z.2.2)) (bnot z.1))) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem M242_loss_ab : Clash (λ z : bool × bool × bool, ((andB (impB z.1 z.2.1) z.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB (impB z.1 z.2.1) z.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem M243_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 z.2.1), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 z.2.1) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩

theorem S244_read : Reads (λ z : bool × bool × bool, (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2)))) (λ z : bool × bool × bool, (impB (andB z.1 (andB (impB z.1 z.2.1) (impB z.2.1 z.2.2))) z.2.2) = tt) :=
  ⟨λ w, tt = tt, by { intro z, cases z with a z, cases z with b c, cases a; cases b; cases c; exact iff.rfl }⟩

theorem A244_loss_ab : Clash (λ z : bool × bool × bool, ((andB z.1 (impB z.1 z.2.1)), (z.1, z.2.1))) (λ z : bool × bool × bool, (impB (andB z.1 (impB z.1 z.2.1)) z.2.2) = tt) :=
  ⟨(tt, (tt, tt)), (tt, (tt, ff)), rfl, rfl, λ h, bool.no_confusion h⟩
end Measure

namespace Ledger
open Tension
structure Block :=
(line : ℕ) (sectionCode : ℕ) (signals : ℕ) (links : ℕ)
(selected : bool) (associated : bool)

def hit (x : Block) := x.signals ≠ 0
def one (x : Block) : ℕ := 1
def exactRow (x : Block) : ℕ := if x.selected then 1 else 0
def hasMark (x : Block) : ℕ := if x.signals=0 then 0 else 1
def selectedMarked (x : Block) : ℕ := if x.selected then hasMark x else 0
def missed (x : Block) : ℕ := if x.links=0 then hasMark x else 0
def gap (x : Block) : ℕ := if x.associated then 0 else 1
def count (m : Block → ℕ) : list Block → ℕ
| [] := 0
| (x::xs) := m x + count xs

def L11 : Block := ⟨11,245,0,0,ff,ff⟩
def L13 : Block := ⟨13,245,0,0,tt,ff⟩
def L15 : Block := ⟨15,245,0,0,ff,ff⟩
def L17 : Block := ⟨17,245,0,0,ff,ff⟩
def L19 : Block := ⟨19,245,0,0,ff,ff⟩
def L21 : Block := ⟨21,245,0,0,ff,ff⟩
def L23 : Block := ⟨23,245,0,0,ff,ff⟩
def L27 : Block := ⟨27,246,0,0,tt,ff⟩
def L29 : Block := ⟨29,246,0,0,ff,ff⟩
def L31 : Block := ⟨31,246,0,0,ff,ff⟩
def L33 : Block := ⟨33,246,0,0,ff,ff⟩
def L35 : Block := ⟨35,246,0,0,ff,ff⟩
def L37 : Block := ⟨37,246,1,2,ff,tt⟩
def L39 : Block := ⟨39,246,1,1,ff,ff⟩
def L41 : Block := ⟨41,246,1,1,ff,ff⟩
def L43 : Block := ⟨43,246,0,1,ff,ff⟩
def L45 : Block := ⟨45,246,0,0,ff,ff⟩
def L47 : Block := ⟨47,246,0,1,ff,ff⟩
def L49 : Block := ⟨49,246,0,0,ff,ff⟩
def L51 : Block := ⟨51,246,0,0,ff,ff⟩
def L53 : Block := ⟨53,246,0,0,ff,ff⟩
def L55 : Block := ⟨55,246,0,0,ff,ff⟩
def L57 : Block := ⟨57,246,0,1,ff,ff⟩
def L59 : Block := ⟨59,246,0,1,ff,ff⟩
def L61 : Block := ⟨61,246,1,2,ff,tt⟩
def L63 : Block := ⟨63,246,0,1,ff,ff⟩
def L65 : Block := ⟨65,246,0,1,ff,ff⟩
def L69 : Block := ⟨69,247,0,0,tt,ff⟩
def L71 : Block := ⟨71,247,0,1,ff,ff⟩
def L73 : Block := ⟨73,247,0,1,ff,ff⟩
def L75 : Block := ⟨75,247,0,1,ff,ff⟩
def L77 : Block := ⟨77,247,0,0,ff,ff⟩
def L79 : Block := ⟨79,247,0,0,ff,ff⟩
def L81 : Block := ⟨81,247,0,0,ff,ff⟩
def L83 : Block := ⟨83,247,0,0,ff,ff⟩
def L89 : Block := ⟨89,1,0,1,ff,tt⟩
def L91 : Block := ⟨91,1,0,0,tt,tt⟩
def L95 : Block := ⟨95,2,0,0,tt,tt⟩
def L97 : Block := ⟨97,2,0,1,ff,ff⟩
def L99 : Block := ⟨99,2,0,0,ff,ff⟩
def L101 : Block := ⟨101,2,1,3,ff,tt⟩
def L105 : Block := ⟨105,3,0,1,ff,tt⟩
def L107 : Block := ⟨107,3,0,2,tt,tt⟩
def L111 : Block := ⟨111,4,0,0,tt,ff⟩
def L115 : Block := ⟨115,5,0,0,tt,tt⟩
def L117 : Block := ⟨117,5,0,1,ff,tt⟩
def L121 : Block := ⟨121,6,0,0,ff,ff⟩
def L123 : Block := ⟨123,6,0,0,ff,ff⟩
def L125 : Block := ⟨125,6,0,0,ff,ff⟩
def L127 : Block := ⟨127,6,0,0,tt,tt⟩
def L129 : Block := ⟨129,6,0,1,ff,tt⟩
def L133 : Block := ⟨133,7,0,0,tt,ff⟩
def L135 : Block := ⟨135,7,1,3,ff,tt⟩
def L139 : Block := ⟨139,8,0,1,tt,tt⟩
def L141 : Block := ⟨141,8,0,1,ff,tt⟩
def L145 : Block := ⟨145,9,0,0,ff,ff⟩
def L147 : Block := ⟨147,9,0,0,ff,ff⟩
def L149 : Block := ⟨149,9,0,0,tt,tt⟩
def L153 : Block := ⟨153,10,0,0,ff,ff⟩
def L155 : Block := ⟨155,10,0,1,tt,tt⟩
def L157 : Block := ⟨157,10,0,1,ff,tt⟩
def L161 : Block := ⟨161,11,0,1,tt,ff⟩
def L163 : Block := ⟨163,11,0,0,ff,ff⟩
def L167 : Block := ⟨167,12,0,0,ff,ff⟩
def L169 : Block := ⟨169,12,0,1,tt,tt⟩
def L171 : Block := ⟨171,12,2,2,ff,tt⟩
def L175 : Block := ⟨175,13,0,0,tt,tt⟩
def L177 : Block := ⟨177,13,1,1,ff,tt⟩
def L181 : Block := ⟨181,14,0,0,tt,tt⟩
def L183 : Block := ⟨183,14,0,0,ff,ff⟩
def L187 : Block := ⟨187,15,0,1,tt,tt⟩
def L191 : Block := ⟨191,16,0,0,tt,ff⟩
def L193 : Block := ⟨193,16,3,4,ff,tt⟩
def L197 : Block := ⟨197,17,0,1,tt,tt⟩
def L201 : Block := ⟨201,18,0,0,tt,ff⟩
def L203 : Block := ⟨203,18,0,0,ff,ff⟩
def L205 : Block := ⟨205,18,0,1,ff,ff⟩
def L207 : Block := ⟨207,18,0,0,ff,ff⟩
def L209 : Block := ⟨209,18,0,1,ff,ff⟩
def L211 : Block := ⟨211,18,0,1,ff,ff⟩
def L223 : Block := ⟨223,19,0,0,ff,ff⟩
def L225 : Block := ⟨225,19,0,0,ff,ff⟩
def L227 : Block := ⟨227,19,0,0,ff,ff⟩
def L229 : Block := ⟨229,19,0,0,tt,tt⟩
def L231 : Block := ⟨231,19,0,1,ff,ff⟩
def L235 : Block := ⟨235,20,0,1,tt,tt⟩
def L237 : Block := ⟨237,20,0,0,ff,ff⟩
def L239 : Block := ⟨239,20,1,3,ff,tt⟩
def L241 : Block := ⟨241,20,0,2,ff,tt⟩
def L245 : Block := ⟨245,21,0,0,tt,ff⟩
def L247 : Block := ⟨247,21,0,0,ff,ff⟩
def L251 : Block := ⟨251,22,0,0,tt,tt⟩
def L255 : Block := ⟨255,23,0,0,tt,tt⟩
def L257 : Block := ⟨257,23,0,1,ff,ff⟩
def L261 : Block := ⟨261,24,0,0,tt,tt⟩
def L263 : Block := ⟨263,24,0,0,ff,ff⟩
def L267 : Block := ⟨267,25,0,0,tt,ff⟩
def L269 : Block := ⟨269,25,1,1,ff,tt⟩
def L277 : Block := ⟨277,26,0,0,tt,ff⟩
def L281 : Block := ⟨281,27,0,0,tt,ff⟩
def L285 : Block := ⟨285,28,0,0,tt,ff⟩
def L287 : Block := ⟨287,28,1,4,ff,tt⟩
def L291 : Block := ⟨291,29,0,0,tt,tt⟩
def L293 : Block := ⟨293,29,1,1,ff,ff⟩
def L297 : Block := ⟨297,30,0,0,tt,ff⟩
def L301 : Block := ⟨301,31,0,0,tt,tt⟩
def L303 : Block := ⟨303,31,0,1,ff,ff⟩
def L307 : Block := ⟨307,32,0,0,tt,tt⟩
def L311 : Block := ⟨311,33,0,1,tt,tt⟩
def L313 : Block := ⟨313,33,0,0,ff,ff⟩
def L317 : Block := ⟨317,34,0,0,tt,ff⟩
def L319 : Block := ⟨319,34,0,1,ff,tt⟩
def L323 : Block := ⟨323,35,0,1,tt,ff⟩
def L325 : Block := ⟨325,35,0,1,ff,tt⟩
def L329 : Block := ⟨329,36,0,0,ff,ff⟩
def L331 : Block := ⟨331,36,1,1,tt,tt⟩
def L339 : Block := ⟨339,37,0,0,tt,ff⟩
def L343 : Block := ⟨343,38,1,1,ff,tt⟩
def L345 : Block := ⟨345,38,0,0,tt,tt⟩
def L349 : Block := ⟨349,39,0,1,tt,tt⟩
def L351 : Block := ⟨351,39,0,0,ff,ff⟩
def L353 : Block := ⟨353,39,0,0,ff,ff⟩
def L359 : Block := ⟨359,40,0,0,ff,ff⟩
def L361 : Block := ⟨361,40,0,0,tt,tt⟩
def L363 : Block := ⟨363,40,0,0,ff,ff⟩
def L367 : Block := ⟨367,41,0,0,tt,ff⟩
def L369 : Block := ⟨369,41,0,0,ff,ff⟩
def L373 : Block := ⟨373,42,0,0,ff,ff⟩
def L375 : Block := ⟨375,42,0,0,tt,ff⟩
def L377 : Block := ⟨377,42,0,1,ff,ff⟩
def L381 : Block := ⟨381,43,0,0,tt,tt⟩
def L385 : Block := ⟨385,44,0,0,tt,tt⟩
def L387 : Block := ⟨387,44,0,0,ff,ff⟩
def L391 : Block := ⟨391,45,0,0,tt,tt⟩
def L395 : Block := ⟨395,46,0,0,tt,tt⟩
def L397 : Block := ⟨397,46,0,0,ff,ff⟩
def L401 : Block := ⟨401,47,0,1,ff,tt⟩
def L403 : Block := ⟨403,47,0,0,tt,tt⟩
def L405 : Block := ⟨405,47,0,0,ff,ff⟩
def L407 : Block := ⟨407,47,0,0,ff,ff⟩
def L409 : Block := ⟨409,47,0,1,ff,ff⟩
def L413 : Block := ⟨413,48,0,1,tt,tt⟩
def L415 : Block := ⟨415,48,0,0,ff,ff⟩
def L417 : Block := ⟨417,48,0,1,ff,ff⟩
def L421 : Block := ⟨421,49,0,0,tt,tt⟩
def L425 : Block := ⟨425,50,0,0,tt,ff⟩
def L427 : Block := ⟨427,50,0,0,ff,ff⟩
def L429 : Block := ⟨429,50,0,1,ff,tt⟩
def L431 : Block := ⟨431,50,1,2,ff,tt⟩
def L433 : Block := ⟨433,50,0,1,ff,tt⟩
def L437 : Block := ⟨437,51,0,0,tt,tt⟩
def L439 : Block := ⟨439,51,1,1,ff,tt⟩
def L443 : Block := ⟨443,52,0,0,tt,ff⟩
def L447 : Block := ⟨447,53,0,1,tt,ff⟩
def L451 : Block := ⟨451,54,0,0,tt,tt⟩
def L453 : Block := ⟨453,54,0,0,ff,ff⟩
def L457 : Block := ⟨457,55,0,0,ff,ff⟩
def L459 : Block := ⟨459,55,0,1,tt,tt⟩
def L463 : Block := ⟨463,56,0,1,tt,ff⟩
def L467 : Block := ⟨467,57,0,1,tt,tt⟩
def L471 : Block := ⟨471,58,0,0,tt,tt⟩
def L473 : Block := ⟨473,58,0,1,ff,tt⟩
def L477 : Block := ⟨477,59,0,0,tt,ff⟩
def L481 : Block := ⟨481,60,0,0,ff,ff⟩
def L483 : Block := ⟨483,60,0,0,ff,ff⟩
def L485 : Block := ⟨485,60,0,1,tt,tt⟩
def L487 : Block := ⟨487,60,0,0,ff,ff⟩
def L489 : Block := ⟨489,60,0,0,ff,ff⟩
def L491 : Block := ⟨491,60,0,0,ff,ff⟩
def L493 : Block := ⟨493,60,0,1,ff,tt⟩
def L499 : Block := ⟨499,61,0,0,tt,ff⟩
def L503 : Block := ⟨503,62,0,0,tt,tt⟩
def L505 : Block := ⟨505,62,0,1,ff,ff⟩
def L509 : Block := ⟨509,63,0,0,tt,tt⟩
def L511 : Block := ⟨511,63,0,1,ff,ff⟩
def L513 : Block := ⟨513,63,0,0,ff,ff⟩
def L517 : Block := ⟨517,64,0,0,tt,tt⟩
def L519 : Block := ⟨519,64,0,1,ff,tt⟩
def L521 : Block := ⟨521,64,0,0,ff,ff⟩
def L525 : Block := ⟨525,65,0,0,tt,ff⟩
def L527 : Block := ⟨527,65,0,0,ff,ff⟩
def L531 : Block := ⟨531,66,0,1,tt,tt⟩
def L533 : Block := ⟨533,66,0,2,ff,tt⟩
def L537 : Block := ⟨537,67,0,1,ff,ff⟩
def L539 : Block := ⟨539,67,1,1,tt,tt⟩
def L543 : Block := ⟨543,68,0,0,tt,tt⟩
def L545 : Block := ⟨545,68,0,1,ff,ff⟩
def L549 : Block := ⟨549,69,0,0,tt,ff⟩
def L553 : Block := ⟨553,70,0,0,tt,tt⟩
def L557 : Block := ⟨557,71,0,1,tt,tt⟩
def L561 : Block := ⟨561,72,0,1,tt,tt⟩
def L565 : Block := ⟨565,73,0,0,tt,tt⟩
def L567 : Block := ⟨567,73,0,1,ff,ff⟩
def L571 : Block := ⟨571,74,0,0,tt,tt⟩
def L575 : Block := ⟨575,75,1,1,tt,tt⟩
def L579 : Block := ⟨579,76,0,0,ff,ff⟩
def L581 : Block := ⟨581,76,0,1,ff,ff⟩
def L583 : Block := ⟨583,76,0,0,tt,tt⟩
def L585 : Block := ⟨585,76,0,0,ff,ff⟩
def L589 : Block := ⟨589,77,0,0,tt,ff⟩
def L591 : Block := ⟨591,77,0,0,ff,ff⟩
def L593 : Block := ⟨593,77,0,0,ff,ff⟩
def L597 : Block := ⟨597,78,0,0,tt,ff⟩
def L599 : Block := ⟨599,78,0,0,ff,ff⟩
def L601 : Block := ⟨601,78,1,1,ff,tt⟩
def L603 : Block := ⟨603,78,0,1,ff,ff⟩
def L605 : Block := ⟨605,78,0,1,ff,ff⟩
def L611 : Block := ⟨611,79,0,0,ff,ff⟩
def L613 : Block := ⟨613,79,0,0,tt,tt⟩
def L617 : Block := ⟨617,80,0,0,tt,ff⟩
def L621 : Block := ⟨621,81,0,0,ff,ff⟩
def L623 : Block := ⟨623,81,0,1,tt,tt⟩
def L627 : Block := ⟨627,82,0,0,ff,ff⟩
def L629 : Block := ⟨629,82,0,1,tt,tt⟩
def L633 : Block := ⟨633,83,0,0,tt,ff⟩
def L635 : Block := ⟨635,83,0,0,ff,ff⟩
def L637 : Block := ⟨637,83,0,0,ff,ff⟩
def L639 : Block := ⟨639,83,0,0,ff,ff⟩
def L641 : Block := ⟨641,83,0,0,ff,ff⟩
def L643 : Block := ⟨643,83,0,0,ff,ff⟩
def L645 : Block := ⟨645,83,0,0,ff,ff⟩
def L647 : Block := ⟨647,83,0,0,ff,ff⟩
def L655 : Block := ⟨655,84,0,0,tt,ff⟩
def L659 : Block := ⟨659,85,0,0,tt,tt⟩
def L667 : Block := ⟨667,86,0,0,tt,tt⟩
def L669 : Block := ⟨669,86,0,1,ff,tt⟩
def L671 : Block := ⟨671,86,0,1,ff,ff⟩
def L675 : Block := ⟨675,87,0,0,tt,tt⟩
def L677 : Block := ⟨677,87,1,1,ff,tt⟩
def L681 : Block := ⟨681,88,0,0,tt,tt⟩
def L683 : Block := ⟨683,88,0,1,ff,tt⟩
def L685 : Block := ⟨685,88,2,1,ff,tt⟩
def L687 : Block := ⟨687,88,3,1,ff,tt⟩
def L689 : Block := ⟨689,88,1,1,ff,tt⟩
def L691 : Block := ⟨691,88,0,1,ff,tt⟩
def L697 : Block := ⟨697,89,0,0,tt,tt⟩
def L699 : Block := ⟨699,89,1,1,ff,tt⟩
def L703 : Block := ⟨703,90,0,0,tt,ff⟩
def L707 : Block := ⟨707,91,0,0,tt,ff⟩
def L711 : Block := ⟨711,92,0,1,tt,tt⟩
def L715 : Block := ⟨715,93,0,1,tt,tt⟩
def L719 : Block := ⟨719,94,0,1,tt,tt⟩
def L723 : Block := ⟨723,95,0,1,tt,tt⟩
def L725 : Block := ⟨725,95,0,2,ff,tt⟩
def L731 : Block := ⟨731,96,0,0,tt,tt⟩
def L735 : Block := ⟨735,97,0,0,tt,tt⟩
def L739 : Block := ⟨739,98,0,0,tt,tt⟩
def L741 : Block := ⟨741,98,0,2,ff,tt⟩
def L749 : Block := ⟨749,99,0,0,tt,ff⟩
def L751 : Block := ⟨751,99,2,2,ff,tt⟩
def L755 : Block := ⟨755,100,0,0,tt,tt⟩
def L757 : Block := ⟨757,100,0,1,ff,tt⟩
def L763 : Block := ⟨763,101,0,0,tt,ff⟩
def L767 : Block := ⟨767,102,0,0,ff,ff⟩
def L769 : Block := ⟨769,102,0,0,ff,ff⟩
def L771 : Block := ⟨771,102,0,0,ff,ff⟩
def L773 : Block := ⟨773,102,0,1,ff,tt⟩
def L775 : Block := ⟨775,102,0,1,ff,tt⟩
def L777 : Block := ⟨777,102,0,1,tt,tt⟩
def L779 : Block := ⟨779,102,0,2,ff,tt⟩
def L785 : Block := ⟨785,103,0,0,ff,ff⟩
def L787 : Block := ⟨787,103,0,1,tt,tt⟩
def L791 : Block := ⟨791,104,0,0,tt,tt⟩
def L793 : Block := ⟨793,104,0,1,ff,tt⟩
def L797 : Block := ⟨797,105,0,0,tt,ff⟩
def L801 : Block := ⟨801,106,0,0,tt,ff⟩
def L807 : Block := ⟨807,107,0,0,tt,ff⟩
def L811 : Block := ⟨811,108,0,1,tt,tt⟩
def L815 : Block := ⟨815,109,0,1,tt,tt⟩
def L819 : Block := ⟨819,110,0,0,tt,tt⟩
def L823 : Block := ⟨823,111,0,0,tt,ff⟩
def L831 : Block := ⟨831,112,0,0,tt,tt⟩
def L833 : Block := ⟨833,112,0,0,ff,ff⟩
def L837 : Block := ⟨837,113,0,0,tt,ff⟩
def L839 : Block := ⟨839,113,0,0,ff,ff⟩
def L843 : Block := ⟨843,114,0,0,tt,tt⟩
def L845 : Block := ⟨845,114,0,0,ff,ff⟩
def L857 : Block := ⟨857,115,0,0,ff,ff⟩
def L859 : Block := ⟨859,115,0,0,ff,ff⟩
def L861 : Block := ⟨861,115,0,1,ff,ff⟩
def L863 : Block := ⟨863,115,0,2,tt,tt⟩
def L871 : Block := ⟨871,116,0,0,tt,tt⟩
def L873 : Block := ⟨873,116,0,0,ff,ff⟩
def L877 : Block := ⟨877,117,0,0,ff,ff⟩
def L879 : Block := ⟨879,117,0,0,ff,ff⟩
def L881 : Block := ⟨881,117,0,1,tt,tt⟩
def L885 : Block := ⟨885,118,0,0,tt,tt⟩
def L889 : Block := ⟨889,119,0,0,ff,ff⟩
def L891 : Block := ⟨891,119,0,2,tt,tt⟩
def L893 : Block := ⟨893,119,1,2,ff,tt⟩
def L895 : Block := ⟨895,119,1,2,ff,tt⟩
def L897 : Block := ⟨897,119,0,1,ff,tt⟩
def L901 : Block := ⟨901,120,0,0,tt,ff⟩
def L909 : Block := ⟨909,121,0,0,ff,ff⟩
def L911 : Block := ⟨911,121,0,1,tt,tt⟩
def L915 : Block := ⟨915,122,0,0,ff,ff⟩
def L917 : Block := ⟨917,122,2,2,tt,tt⟩
def L923 : Block := ⟨923,123,0,0,tt,tt⟩
def L927 : Block := ⟨927,124,0,0,tt,tt⟩
def L929 : Block := ⟨929,124,0,0,ff,ff⟩
def L935 : Block := ⟨935,125,0,0,tt,ff⟩
def L937 : Block := ⟨937,125,0,1,ff,ff⟩
def L941 : Block := ⟨941,126,0,0,tt,tt⟩
def L943 : Block := ⟨943,126,1,1,ff,ff⟩
def L947 : Block := ⟨947,127,0,0,tt,tt⟩
def L951 : Block := ⟨951,128,0,0,tt,tt⟩
def L953 : Block := ⟨953,128,0,0,ff,ff⟩
def L957 : Block := ⟨957,129,0,0,tt,tt⟩
def L961 : Block := ⟨961,130,0,0,tt,ff⟩
def L963 : Block := ⟨963,130,0,1,ff,tt⟩
def L965 : Block := ⟨965,130,0,1,ff,tt⟩
def L971 : Block := ⟨971,131,0,0,tt,tt⟩
def L977 : Block := ⟨977,132,0,0,tt,tt⟩
def L983 : Block := ⟨983,133,0,0,ff,ff⟩
def L985 : Block := ⟨985,133,0,0,tt,tt⟩
def L989 : Block := ⟨989,134,0,0,tt,ff⟩
def L995 : Block := ⟨995,135,0,1,tt,tt⟩
def L999 : Block := ⟨999,136,0,0,ff,ff⟩
def L1001 : Block := ⟨1001,136,0,1,ff,tt⟩
def L1003 : Block := ⟨1003,136,0,1,ff,tt⟩
def L1005 : Block := ⟨1005,136,0,1,tt,tt⟩
def L1009 : Block := ⟨1009,137,0,0,tt,tt⟩
def L1013 : Block := ⟨1013,138,0,0,tt,ff⟩
def L1017 : Block := ⟨1017,139,0,0,tt,tt⟩
def L1021 : Block := ⟨1021,140,0,0,tt,tt⟩
def L1023 : Block := ⟨1023,140,0,0,ff,ff⟩
def L1025 : Block := ⟨1025,140,0,1,ff,ff⟩
def L1027 : Block := ⟨1027,140,0,0,ff,ff⟩
def L1029 : Block := ⟨1029,140,0,0,ff,ff⟩
def L1031 : Block := ⟨1031,140,0,1,ff,tt⟩
def L1035 : Block := ⟨1035,141,0,0,tt,ff⟩
def L1037 : Block := ⟨1037,141,0,0,ff,ff⟩
def L1039 : Block := ⟨1039,141,0,0,ff,ff⟩
def L1041 : Block := ⟨1041,141,0,0,ff,ff⟩
def L1043 : Block := ⟨1043,141,0,1,ff,ff⟩
def L1045 : Block := ⟨1045,141,0,0,ff,ff⟩
def L1051 : Block := ⟨1051,142,0,0,tt,tt⟩
def L1053 : Block := ⟨1053,142,0,0,ff,ff⟩
def L1057 : Block := ⟨1057,143,0,0,ff,ff⟩
def L1059 : Block := ⟨1059,143,0,1,tt,tt⟩
def L1063 : Block := ⟨1063,144,0,0,tt,tt⟩
def L1067 : Block := ⟨1067,145,0,0,tt,ff⟩
def L1071 : Block := ⟨1071,146,0,0,tt,ff⟩
def L1075 : Block := ⟨1075,147,0,1,tt,tt⟩
def L1077 : Block := ⟨1077,147,0,0,ff,ff⟩
def L1081 : Block := ⟨1081,148,0,0,ff,ff⟩
def L1083 : Block := ⟨1083,148,0,0,ff,ff⟩
def L1085 : Block := ⟨1085,148,0,0,ff,ff⟩
def L1087 : Block := ⟨1087,148,0,0,ff,ff⟩
def L1089 : Block := ⟨1089,148,0,0,tt,tt⟩
def L1093 : Block := ⟨1093,149,0,0,tt,ff⟩
def L1099 : Block := ⟨1099,150,0,0,tt,ff⟩
def L1101 : Block := ⟨1101,150,0,0,ff,ff⟩
def L1105 : Block := ⟨1105,151,0,0,tt,ff⟩
def L1109 : Block := ⟨1109,152,0,0,tt,ff⟩
def L1115 : Block := ⟨1115,153,0,0,ff,ff⟩
def L1117 : Block := ⟨1117,153,0,1,tt,tt⟩
def L1119 : Block := ⟨1119,153,0,1,ff,tt⟩
def L1123 : Block := ⟨1123,154,0,0,tt,tt⟩
def L1125 : Block := ⟨1125,154,0,0,ff,ff⟩
def L1131 : Block := ⟨1131,155,0,0,tt,tt⟩
def L1135 : Block := ⟨1135,156,0,1,tt,tt⟩
def L1139 : Block := ⟨1139,157,0,0,tt,ff⟩
def L1143 : Block := ⟨1143,158,0,0,tt,tt⟩
def L1147 : Block := ⟨1147,159,0,0,ff,ff⟩
def L1149 : Block := ⟨1149,159,0,1,tt,tt⟩
def L1151 : Block := ⟨1151,159,0,0,ff,ff⟩
def L1153 : Block := ⟨1153,159,0,0,ff,ff⟩
def L1161 : Block := ⟨1161,160,0,0,tt,tt⟩
def L1165 : Block := ⟨1165,161,0,0,tt,ff⟩
def L1169 : Block := ⟨1169,162,0,0,ff,ff⟩
def L1171 : Block := ⟨1171,162,0,0,ff,ff⟩
def L1173 : Block := ⟨1173,162,0,0,ff,ff⟩
def L1175 : Block := ⟨1175,162,0,1,tt,tt⟩
def L1183 : Block := ⟨1183,163,0,0,tt,ff⟩
def L1185 : Block := ⟨1185,163,0,0,ff,ff⟩
def L1189 : Block := ⟨1189,164,0,0,tt,tt⟩
def L1191 : Block := ⟨1191,164,0,0,ff,ff⟩
def L1193 : Block := ⟨1193,164,1,1,ff,tt⟩
def L1197 : Block := ⟨1197,165,0,0,tt,ff⟩
def L1199 : Block := ⟨1199,165,0,1,ff,tt⟩
def L1205 : Block := ⟨1205,166,0,0,ff,ff⟩
def L1207 : Block := ⟨1207,166,0,0,ff,ff⟩
def L1209 : Block := ⟨1209,166,1,2,tt,tt⟩
def L1211 : Block := ⟨1211,166,0,0,ff,ff⟩
def L1215 : Block := ⟨1215,167,0,0,tt,tt⟩
def L1217 : Block := ⟨1217,167,1,7,ff,tt⟩
def L1221 : Block := ⟨1221,168,0,0,tt,tt⟩
def L1225 : Block := ⟨1225,169,0,0,tt,tt⟩
def L1227 : Block := ⟨1227,169,0,1,ff,tt⟩
def L1231 : Block := ⟨1231,170,0,1,tt,tt⟩
def L1233 : Block := ⟨1233,170,0,0,ff,ff⟩
def L1237 : Block := ⟨1237,171,0,0,tt,ff⟩
def L1239 : Block := ⟨1239,171,0,0,ff,ff⟩
def L1241 : Block := ⟨1241,171,0,0,ff,ff⟩
def L1249 : Block := ⟨1249,172,0,0,tt,tt⟩
def L1251 : Block := ⟨1251,172,0,1,ff,tt⟩
def L1255 : Block := ⟨1255,173,0,3,tt,tt⟩
def L1257 : Block := ⟨1257,173,1,4,ff,tt⟩
def L1265 : Block := ⟨1265,174,1,2,tt,tt⟩
def L1269 : Block := ⟨1269,175,0,1,tt,tt⟩
def L1273 : Block := ⟨1273,176,0,0,tt,tt⟩
def L1281 : Block := ⟨1281,177,0,0,ff,ff⟩
def L1283 : Block := ⟨1283,177,0,0,ff,ff⟩
def L1285 : Block := ⟨1285,177,0,1,tt,tt⟩
def L1293 : Block := ⟨1293,178,0,0,tt,ff⟩
def L1295 : Block := ⟨1295,178,1,2,ff,tt⟩
def L1297 : Block := ⟨1297,178,0,1,ff,tt⟩
def L1301 : Block := ⟨1301,179,0,1,tt,tt⟩
def L1305 : Block := ⟨1305,180,0,0,tt,ff⟩
def L1311 : Block := ⟨1311,181,0,0,tt,ff⟩
def L1313 : Block := ⟨1313,181,1,1,ff,ff⟩
def L1317 : Block := ⟨1317,182,0,0,tt,ff⟩
def L1319 : Block := ⟨1319,182,0,0,ff,ff⟩
def L1327 : Block := ⟨1327,183,0,0,tt,tt⟩
def L1329 : Block := ⟨1329,183,0,0,ff,ff⟩
def L1333 : Block := ⟨1333,184,0,0,tt,tt⟩
def L1335 : Block := ⟨1335,184,0,0,ff,ff⟩
def L1337 : Block := ⟨1337,184,0,1,ff,tt⟩
def L1341 : Block := ⟨1341,185,0,0,ff,ff⟩
def L1343 : Block := ⟨1343,185,0,0,tt,tt⟩
def L1347 : Block := ⟨1347,186,0,0,ff,ff⟩
def L1349 : Block := ⟨1349,186,0,0,tt,ff⟩
def L1353 : Block := ⟨1353,187,0,0,tt,ff⟩
def L1355 : Block := ⟨1355,187,0,0,ff,ff⟩
def L1359 : Block := ⟨1359,188,0,1,tt,tt⟩
def L1363 : Block := ⟨1363,189,0,0,tt,ff⟩
def L1365 : Block := ⟨1365,189,0,0,ff,ff⟩
def L1373 : Block := ⟨1373,190,0,0,ff,ff⟩
def L1375 : Block := ⟨1375,190,1,2,tt,tt⟩
def L1383 : Block := ⟨1383,191,0,0,tt,tt⟩
def L1387 : Block := ⟨1387,192,0,0,tt,ff⟩
def L1391 : Block := ⟨1391,193,0,0,ff,ff⟩
def L1393 : Block := ⟨1393,193,0,0,ff,ff⟩
def L1395 : Block := ⟨1395,193,0,0,ff,ff⟩
def L1397 : Block := ⟨1397,193,0,0,ff,ff⟩
def L1399 : Block := ⟨1399,193,0,0,ff,ff⟩
def L1401 : Block := ⟨1401,193,0,1,ff,tt⟩
def L1403 : Block := ⟨1403,193,0,1,tt,tt⟩
def L1409 : Block := ⟨1409,194,0,0,tt,tt⟩
def L1411 : Block := ⟨1411,194,0,1,ff,ff⟩
def L1417 : Block := ⟨1417,195,0,0,tt,tt⟩
def L1419 : Block := ⟨1419,195,0,2,ff,tt⟩
def L1423 : Block := ⟨1423,196,0,1,tt,tt⟩
def L1427 : Block := ⟨1427,197,0,0,tt,ff⟩
def L1431 : Block := ⟨1431,198,0,1,ff,tt⟩
def L1433 : Block := ⟨1433,198,1,1,tt,tt⟩
def L1437 : Block := ⟨1437,199,0,0,tt,tt⟩
def L1443 : Block := ⟨1443,200,0,0,tt,tt⟩
def L1447 : Block := ⟨1447,201,0,1,tt,tt⟩
def L1451 : Block := ⟨1451,202,0,0,tt,ff⟩
def L1455 : Block := ⟨1455,203,0,0,tt,tt⟩
def L1461 : Block := ⟨1461,204,0,0,tt,ff⟩
def L1463 : Block := ⟨1463,204,0,0,ff,ff⟩
def L1465 : Block := ⟨1465,204,0,0,ff,ff⟩
def L1467 : Block := ⟨1467,204,2,2,ff,tt⟩
def L1469 : Block := ⟨1469,204,0,0,ff,ff⟩
def L1473 : Block := ⟨1473,205,0,0,tt,tt⟩
def L1477 : Block := ⟨1477,206,0,0,tt,ff⟩
def L1481 : Block := ⟨1481,207,0,0,tt,tt⟩
def L1485 : Block := ⟨1485,208,0,0,tt,ff⟩
def L1487 : Block := ⟨1487,208,0,0,ff,ff⟩
def L1491 : Block := ⟨1491,209,0,1,tt,tt⟩
def L1495 : Block := ⟨1495,210,0,0,tt,tt⟩
def L1499 : Block := ⟨1499,211,0,0,tt,tt⟩
def L1503 : Block := ⟨1503,212,0,0,tt,tt⟩
def L1509 : Block := ⟨1509,213,0,0,ff,ff⟩
def L1511 : Block := ⟨1511,213,0,1,tt,tt⟩
def L1513 : Block := ⟨1513,213,0,0,ff,ff⟩
def L1515 : Block := ⟨1515,213,0,0,ff,ff⟩
def L1519 : Block := ⟨1519,214,0,1,tt,ff⟩
def L1521 : Block := ⟨1521,214,1,1,ff,tt⟩
def L1523 : Block := ⟨1523,214,1,1,ff,tt⟩
def L1525 : Block := ⟨1525,214,0,0,ff,ff⟩
def L1529 : Block := ⟨1529,215,0,0,ff,ff⟩
def L1531 : Block := ⟨1531,215,0,0,tt,tt⟩
def L1537 : Block := ⟨1537,216,0,1,tt,tt⟩
def L1541 : Block := ⟨1541,217,0,0,tt,ff⟩
def L1545 : Block := ⟨1545,218,0,0,tt,tt⟩
def L1549 : Block := ⟨1549,219,0,0,tt,ff⟩
def L1553 : Block := ⟨1553,220,0,1,tt,tt⟩
def L1557 : Block := ⟨1557,221,0,1,tt,tt⟩
def L1561 : Block := ⟨1561,222,0,1,tt,tt⟩
def L1567 : Block := ⟨1567,223,0,0,tt,ff⟩
def L1571 : Block := ⟨1571,224,0,0,tt,ff⟩
def L1575 : Block := ⟨1575,225,0,0,tt,ff⟩
def L1583 : Block := ⟨1583,226,0,0,tt,ff⟩
def L1587 : Block := ⟨1587,227,0,0,tt,ff⟩
def L1591 : Block := ⟨1591,228,0,0,tt,ff⟩
def L1595 : Block := ⟨1595,229,0,0,tt,ff⟩
def L1599 : Block := ⟨1599,230,0,0,tt,ff⟩
def L1603 : Block := ⟨1603,231,0,0,ff,ff⟩
def L1605 : Block := ⟨1605,231,0,2,tt,tt⟩
def L1607 : Block := ⟨1607,231,0,1,ff,ff⟩
def L1609 : Block := ⟨1609,231,0,1,ff,ff⟩
def L1613 : Block := ⟨1613,232,0,0,tt,tt⟩
def L1621 : Block := ⟨1621,233,0,0,tt,ff⟩
def L1625 : Block := ⟨1625,234,0,1,tt,tt⟩
def L1629 : Block := ⟨1629,235,0,0,tt,ff⟩
def L1635 : Block := ⟨1635,236,0,0,tt,tt⟩
def L1639 : Block := ⟨1639,237,0,0,tt,ff⟩
def L1643 : Block := ⟨1643,238,0,0,tt,tt⟩
def L1645 : Block := ⟨1645,238,0,0,ff,ff⟩
def L1649 : Block := ⟨1649,239,0,0,ff,ff⟩
def L1651 : Block := ⟨1651,239,0,0,tt,tt⟩
def L1655 : Block := ⟨1655,240,0,0,tt,ff⟩
def L1659 : Block := ⟨1659,241,0,0,tt,tt⟩
def L1663 : Block := ⟨1663,242,0,0,tt,ff⟩
def L1667 : Block := ⟨1667,243,0,0,tt,ff⟩
def L1671 : Block := ⟨1671,244,0,1,tt,tt⟩
def prefaces0 : list Block := [L11, L13, L15, L17, L19, L21, L23, L27, L29, L31, L33, L35, L37, L39, L41, L43, L45, L47, L49]
def prefaces1 : list Block := [L51, L53, L55, L57, L59, L61, L63, L65, L69, L71, L73, L75, L77, L79, L81, L83]
def prefaces (m : Block → ℕ) : ℕ := count m prefaces0 + count m prefaces1
def numbered0 : list Block := [L89, L91, L95, L97, L99, L101, L105, L107, L111, L115, L117, L121, L123, L125, L127, L129, L133, L135, L139]
def numbered1 : list Block := [L141, L145, L147, L149, L153, L155, L157, L161, L163, L167, L169, L171, L175, L177, L181, L183, L187, L191, L193]
def numbered2 : list Block := [L197, L201, L203, L205, L207, L209, L211, L223, L225, L227, L229, L231, L235, L237, L239, L241, L245, L247, L251]
def numbered3 : list Block := [L255, L257, L261, L263, L267, L269, L277, L281, L285, L287, L291, L293, L297, L301, L303, L307, L311, L313, L317]
def numbered4 : list Block := [L319, L323, L325, L329, L331, L339, L343, L345, L349, L351, L353, L359, L361, L363, L367, L369, L373, L375, L377]
def numbered5 : list Block := [L381, L385, L387, L391, L395, L397, L401, L403, L405, L407, L409, L413, L415, L417, L421, L425, L427, L429, L431]
def numbered6 : list Block := [L433, L437, L439, L443, L447, L451, L453, L457, L459, L463, L467, L471, L473, L477, L481, L483, L485, L487, L489]
def numbered7 : list Block := [L491, L493, L499, L503, L505, L509, L511, L513, L517, L519, L521, L525, L527, L531, L533, L537, L539, L543, L545]
def numbered8 : list Block := [L549, L553, L557, L561, L565, L567, L571, L575, L579, L581, L583, L585, L589, L591, L593, L597, L599, L601, L603]
def numbered9 : list Block := [L605, L611, L613, L617, L621, L623, L627, L629, L633, L635, L637, L639, L641, L643, L645, L647, L655, L659, L667]
def numbered10 : list Block := [L669, L671, L675, L677, L681, L683, L685, L687, L689, L691, L697, L699, L703, L707, L711, L715, L719, L723, L725]
def numbered11 : list Block := [L731, L735, L739, L741, L749, L751, L755, L757, L763, L767, L769, L771, L773, L775, L777, L779, L785, L787, L791]
def numbered12 : list Block := [L793, L797, L801, L807, L811, L815, L819, L823, L831, L833, L837, L839, L843, L845, L857, L859, L861, L863, L871]
def numbered13 : list Block := [L873, L877, L879, L881, L885, L889, L891, L893, L895, L897, L901, L909, L911, L915, L917, L923, L927, L929, L935]
def numbered14 : list Block := [L937, L941, L943, L947, L951, L953, L957, L961, L963, L965, L971, L977, L983, L985, L989, L995, L999, L1001, L1003]
def numbered15 : list Block := [L1005, L1009, L1013, L1017, L1021, L1023, L1025, L1027, L1029, L1031, L1035, L1037, L1039, L1041, L1043, L1045, L1051, L1053, L1057]
def numbered16 : list Block := [L1059, L1063, L1067, L1071, L1075, L1077, L1081, L1083, L1085, L1087, L1089, L1093, L1099, L1101, L1105, L1109, L1115, L1117, L1119]
def numbered17 : list Block := [L1123, L1125, L1131, L1135, L1139, L1143, L1147, L1149, L1151, L1153, L1161, L1165, L1169, L1171, L1173, L1175, L1183, L1185, L1189]
def numbered18 : list Block := [L1191, L1193, L1197, L1199, L1205, L1207, L1209, L1211, L1215, L1217, L1221, L1225, L1227, L1231, L1233, L1237, L1239, L1241, L1249]
def numbered19 : list Block := [L1251, L1255, L1257, L1265, L1269, L1273, L1281, L1283, L1285, L1293, L1295, L1297, L1301, L1305, L1311, L1313, L1317, L1319, L1327]
def numbered20 : list Block := [L1329, L1333, L1335, L1337, L1341, L1343, L1347, L1349, L1353, L1355, L1359, L1363, L1365, L1373, L1375, L1383, L1387, L1391, L1393]
def numbered21 : list Block := [L1395, L1397, L1399, L1401, L1403, L1409, L1411, L1417, L1419, L1423, L1427, L1431, L1433, L1437, L1443, L1447, L1451, L1455, L1461]
def numbered22 : list Block := [L1463, L1465, L1467, L1469, L1473, L1477, L1481, L1485, L1487, L1491, L1495, L1499, L1503, L1509, L1511, L1513, L1515, L1519, L1521]
def numbered23 : list Block := [L1523, L1525, L1529, L1531, L1537, L1541, L1545, L1549, L1553, L1557, L1561, L1567, L1571, L1575, L1583, L1587, L1591, L1595, L1599]
def numbered24 : list Block := [L1603, L1605, L1607, L1609, L1613, L1621, L1625, L1629, L1635, L1639, L1643, L1645, L1649, L1651, L1655, L1659, L1663, L1667, L1671]
def numbered (m : Block → ℕ) : ℕ := count m numbered0 + count m numbered1 + count m numbered2 + count m numbered3 + count m numbered4 + count m numbered5 + count m numbered6 + count m numbered7 + count m numbered8 + count m numbered9 + count m numbered10 + count m numbered11 + count m numbered12 + count m numbered13 + count m numbered14 + count m numbered15 + count m numbered16 + count m numbered17 + count m numbered18 + count m numbered19 + count m numbered20 + count m numbered21 + count m numbered22 + count m numbered23 + count m numbered24
def allRows (m : Block → ℕ) := prefaces m + numbered m

theorem counts : prefaces one = 35 ∧ numbered one = 475 ∧ numbered exactRow=244 :=
⟨rfl,rfl,rfl⟩
theorem audit : numbered hasMark=38 ∧ numbered selectedMarked=8 ∧
 numbered Block.signals=47 ∧ allRows hasMark=42 ∧ allRows Block.signals=51 :=
⟨rfl,rfl,rfl,rfl,rfl⟩
theorem coverage : allRows missed=0 ∧ allRows Block.links=225 ∧ allRows gap=281 :=
⟨rfl,rfl,rfl⟩

theorem same_section : L1257.sectionCode=L1255.sectionCode ∧ hit L1257 ∧ ¬hit L1255 :=
⟨rfl,by {unfold hit L1257, exact dec_trivial},λ h,h rfl⟩

theorem reported_vs_true (X : Type) (recorded : X → Prop) (x : X) (h : recorded x) :
  ∃ interpretation : X → Prop, recorded x ∧ ¬ interpretation x :=
⟨λ _,false,h,id⟩
end Ledger

