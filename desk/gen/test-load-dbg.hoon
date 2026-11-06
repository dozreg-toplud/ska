::  Debug +load: compare the state of version 0 in a dojo variable (bound
::  with the previous library, =lon +ska!test-ska-lon) with a fresh state
::  of the same pokes, and the memoization of the migrated memo.
::    +ska!test-load-dbg lon
::
/+  nc=nock-compilation
/+  hoot-zpdt
/+  hoot-zpdt-fol
::
:-  %say  |=  [* [old=* ~] ~]
=/  subject  ..ride:hoot-zpdt
=/  ride=^
  =>  subject
  ;;  ^
  !=
  (ride %noun '42')
?>  ?=([jets=* final=[memo=* graph=*] code=* fols=* calls=*] old)
=/  memo-old=memo:nc
  ~>  %bout.[0 leaf+"cast old memo"]
  ;;(memo:nc memo.final.old)
=/  code-old=(map bell:nc code-entry:nc)
  ~>  %bout.[0 leaf+"cast old code"]
  ;;((map bell:nc code-entry:nc) code.old)
=/  migrated=memo:nc
  %-  ~(run by memo-old)
  |=  i=(map sock:nc [id=identity:nc =datum:nc])
  (~(run by i) memo-final-entry:nc)
::  fresh
::
=|  l=long-ska:nc
=.  l  +:(ska-poke:nc [&+~ hoot-zpdt-fol] l)
=.  l
  ~>  %bout.[0 leaf+"fresh ride poke"]
  +:(ska-poke:nc [&+subject ride] l)
::  the identities the ride poke finds, with their whole subjects: what the
::  analysis looks up
::
=/  boot=long-ska:nc  +:(ska-poke:nc [&+~ hoot-zpdt-fol] *long-ska:nc)
=/  ids=(list [id=identity:nc d=datum:nc])
  ~>  %bout.[0 leaf+"ska-graph of the ride poke"]
  ~(tap by (ska-graph:nc [&+subject ride] boot))
=/  hits
  |=  m=memo:nc
  ^-  @ud
  %+  roll  ids
  |=  [[id=identity:nc *] n=@ud]
  ?~((git:mi:nc m fol.id more.id) n +(n))
=/  nontrivial-indi  (lent (skim ids |=([* d=datum:nc] !=(| indi.d))))
::  the differing memo entries, and where the first differing nomm differs
::
::  nouns are never printed whole: they embed kernel constants
::
=/  tag  |=(n=* ?@(n <n> ?@(-.n <-.n> "cell")))
=/  nomm-diff
  |=  [a=* b=*]
  ^-  tape
  =|  path=tape
  |-  ^-  tape
  ?:  =(a b)  "{path}: equal"
  ?:  |(?=(@ a) ?=(@ b))
    "{path}: migrated {(scag 80 ?@(a <a> "cell {<(mug a)>}"))} | fresh {(scag 80 ?@(b <b> "cell {<(mug b)>}"))}"
  ?:  =(-.a -.b)  $(a +.a, b +.b, path (weld path "+"))
  ?:  =(+.a +.b)  $(a -.a, b -.b, path (weld path "-"))
  "{path}: both halves differ, heads {<(mug -.a)>}/{<(mug -.b)>} tails {<(mug +.a)>}/{<(mug +.b)>}"
=/  diff=(list tape)
  =/  fols  ~(tap in (~(uni in ~(key by migrated)) ~(key by memo.l)))
  =|  shown=@ud
  |-  ^-  (list tape)
  ?~  fols  ~
  =/  a  (~(get by migrated) i.fols)
  =/  b  (~(get by memo.l) i.fols)
  ?:  =(a b)  $(fols t.fols)
  ?~  a  ["formula only in fresh: {<(mug i.fols)>} {<=(i.fols ride)>}" $(fols t.fols)]
  ?~  b
    :_  $(fols t.fols)
    ?.  ?=([%11 * *] i.fols)  "formula only in migrated: {<(mug i.fols)>} {(tag i.fols)}"
    "formula only in migrated: {<(mug i.fols)>} hint {(tag +<.i.fols)} {?@(+<.i.fols "" (tag -.+<.i.fols))}, body = ride: {<=(+>.i.fols ride)>}"
  =/  ea  ~(tap by u.a)
  =/  eb  ~(tap by u.b)
  :-  "formula {<(mug i.fols)>}: migrated {<(lent ea)>} entries, fresh {<(lent eb)>}"
  ?.  &(?=([* ~] ea) ?=([* ~] eb))  $(fols t.fols)
  =/  [ka=sock:nc ida=identity:nc da=datum:nc]  i.ea
  =/  [kb=sock:nc idb=identity:nc db=datum:nc]  i.eb
  :-  "  same key {<=(ka kb)>} id {<=(ida idb)>} less-code {<=(less-code.da less-code.db)>} indi {<=(indi.da indi.db)>} prod {<=(prod.da prod.db)>} map {<=(map.da map.db)>} nomm {<=(nomm.da nomm.db)>} area {<=(area.da area.db)>}"
  ?:  |(=(nomm.da nomm.db) (gte shown 3))  $(fols t.fols)
  :-  "  nomm {(nomm-diff nomm.da nomm.db)}"
  $(fols t.fols, shown +(shown))
:-  %tang
%-  flop
%+  turn
  %-  zing
  :~  :~  "old code = fresh code: {<=(code-old code.l)>} ({<~(wyt by code-old)>} vs {<~(wyt by code.l)>} bells)"
          "migrated memo = fresh memo: {<=(migrated memo.l)>}"
          "of {<(lent ids)>} identities ({<nontrivial-indi>} with indi), hits on migrated memo: {<(hits migrated)>}, on fresh memo: {<(hits memo.l)>}, on old memo: {<(hits memo-old)>}"
          "root hit migrated: {<?=(^ (git:mi:nc migrated ride &+subject))>} fresh: {<?=(^ (git:mi:nc memo.l ride &+subject))>} old: {<?=(^ (git:mi:nc memo-old ride &+subject))>}"
          "ride formula {<(mug ride)>} in old memo: {<(~(has by memo-old) ride)>}, in fresh memo: {<(~(has by memo.l) ride)>}; old memo formulas {<~(wyt by memo-old)>}, fresh {<~(wyt by memo.l)>}"
      ==
      diff
      ~["%test-load-dbg-done"]
  ==
|=(t=tape leaf+t)
